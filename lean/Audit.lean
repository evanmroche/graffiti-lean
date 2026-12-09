import WOWII177.Repo
import WOWII449.Conjecture449
import WOWII133.Partial
import WOWIIDisproofs.Wowii401b
import WOWIIDisproofs.Wowii402
import WOWIIDisproofs.Wowii425d
import WOWIIDisproofs.Wowii444
import Crystal.Bridge
import Box.Counterexample
import Box.AllDimensions

/-! Axiom audit. Run `lake env lean Audit.lean` after `lake build`.
Every line should list only `propext`, `Classical.choice` and `Quot.sound`. -/

-- Graffiti.pc 177, our statement and the formal-conjectures statement
#print axioms WOWII177.conjecture177
#print axioms WOWII177.conjecture177_formal_conjectures
#print axioms WOWII177.conjecture177_iff_repo
#print axioms WOWII177.exists_connected_dominating_set

-- Graffiti.pc 449
#print axioms WOWII449.conjecture449

-- Graffiti.pc 133, the proved part
#print axioms WOWII133.conjecture133_of_l_le
#print axioms WOWII133.conjecture133_of_denseCase

-- Counterexamples
#print axioms Wowii401b.not_conjecture401b
#print axioms Wowii402.not_conjecture402
#print axioms Wowii425d.not_conjecture425d_set
#print axioms Wowii425d.not_conjecture425d_val
#print axioms Wowii444.not_conjecture444

-- Crystal uniqueness conjecture: partial results (the conjecture itself remains open)
#print axioms Crystal.vieta_dvd
#print axioms Crystal.dvd_iff_exists
#print axioms Crystal.odd_of_dvd
#print axioms Crystal.eq_of_isSquare_mul
#print axioms Crystal.isCrystalWithComponents_of_dvd
#print axioms Crystal.crystals_components_unique_of_isSquare

-- Minimal-surface boxes are not unique (Rotgé–Tenenbaum question, arXiv 2602.02349)
#print axioms Box.lower_bound
#print axioms Box.not_minimum_surface_box_unique
#print axioms Box.isMin_snoc
#print axioms Box.not_unique_of_three_le
