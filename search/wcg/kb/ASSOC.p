prec h u a b c
axiom X = (Y*X)*(X*(Z*Y))
axiom u*X = h
axiom X*u = h
lemma:KS (h*(X*Y))*((X*h)*Z) = X*Y
lemma:T1 h*(h*(X*Y)) = (h*(h*X))*(h*(h*Y))
lemma:T5 ((h*(X*Y))*Z)*(Y*h) = Y
lemma:T6 (X*Y)*(((X*h)*h)*h) = (X*h)*h
lemma:T4 (h*(X*((X*Y)*Z)))*Y = X*Y
lemma:J1 (h*((h*X)*(Y*h)))*(X*h) = (h*X)*(Y*h)
lemma:J2 (h*X)*(((h*Y)*(X*h))*h) = (h*Y)*(X*h)
lemma:TC X*((Y*h)*h) = Y*((X*h)*h)
goal (h*((h*a)*(b*h)))*(c*h) = (h*a)*(((h*b)*(c*h))*h)
