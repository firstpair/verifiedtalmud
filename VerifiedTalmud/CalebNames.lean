import VerifiedTalmud.Catalog
/-! Jerusalem Kiddushin 1:2:23. Treat the stated numbers as
reports in the argument. Preserve the qualification identifying two Caleb
labels as a switch. No biological inference or historical dating follows. -/
namespace Talmud.CalebNames
open Catalog

def reading : List String := ["וּכְמָאן", "דְּאָמַר.", "הוּא", "כָּלֵב", "בֶּן", "חֶצְרוֹן", "הוּא", "כָּלֵב", "בֶּן", "יְפוּנֶּה."]

def reported (same : Prop) (p : Person) (age : Nat) :=
  (p = «ahaz» ∧ age = 9) ∨ (p = «haran» ∧ age = 6) ∨
  ((p = «caleb» ∨ (p = «caleb-b-hesron» ∧ same)) ∧ age = 10)
theorem conditional (s : Prop) :
    (∀ n, reported s «caleb-b-hesron» n ↔ reported s «caleb» n) ↔ s := by
  simp [reported,show «caleb-b-hesron» ≠ «ahaz» by decide, show «caleb-b-hesron» ≠ «haran» by decide,
      show «caleb-b-hesron» ≠ «caleb» by decide, show «caleb» ≠ «ahaz» by decide, show «caleb» ≠ «haran» by decide]
theorem separate (s : Prop) (p : Person) : reported s p 10 ∧ p ≠ «caleb» ↔ p = «caleb-b-hesron» ∧ s := by
  have : «caleb-b-hesron» ≠ «caleb» := by decide
  unfold reported
  grind
theorem rank (s : Prop) (a h c : Nat) (x : reported s «ahaz» a)
    (y : reported s «haran» h) (z : reported s «caleb» c) : h+3=a ∧ a+1=c := by
  have : ([«ahaz»,«haran»,«caleb»,«caleb-b-hesron»] : List Person).Nodup := by decide
  simp [List.nodup_cons] at this
  unfold reported at *
  grind
theorem least (s : Prop) (p : Person) (n : Nat) (h : reported s p n) :
    n < 9 ↔ p = «haran» := by
  have : «ahaz» ≠ «haran» := by decide
  have : «caleb» ≠ «haran» := by decide
  have : «caleb-b-hesron» ≠ «haran» := by decide
  unfold reported at h
  grind

end Talmud.CalebNames
