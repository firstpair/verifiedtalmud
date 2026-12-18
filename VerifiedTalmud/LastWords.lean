import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LastWords
open Catalog
set_option autoImplicit false

def candidate (p : Person) (i : Nat) (w : Prop) (n : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (w ∧ i<n)

def attribution14 : List String := ["זוטרא", "בר", "טוביה", "הוה", "קפסיק", "סידרא", "קמיה", "דרב", "יהודה", "כי", "מטא", "להאי", "פסוקא", "(שמואל", "ב", "כג,", "א)", "ואלה", "דברי", "דוד", "האחרונים", "א\"ל", "אחרונים", "מכלל", "דאיכא", "ראשונים", "ראשונים", "מאי", "נינהו"]

def participant (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((attribution14.drop 0).take 3 = ["זוטרא", "בר", "טוביה"]) else
  if p = «king-david» then decide ((attribution14.drop 19).take 1 = ["דוד"]) else
  false

theorem known (i j : Nat) (a b : Prop) (n : Nat) (x : candidate «rav-yehudah-b-yechezkel» i a n) (y : candidate «rav-yehudah-b-yechezkel» j b n) (h : i<j) : (participant «rav-zutra-b-tuviah» = true ∧
     participant «king-david» = true) ∧
    (candidate «rav-yehudah-b-yechezkel» i a j ∧ ¬ candidate «rav-yehudah-b-yechezkel» j b i ∧ ¬ candidate «rav-yehudah-b-yechezkel» n True n) := by
  refine ⟨by decide, ?_⟩
  unfold candidate at *
  grind

theorem identity (i j : Nat) (a b : Prop) (n : Nat) (x : candidate «rav-yehudah-b-yechezkel» i a n ∨ candidate «rav-yehudah-b-yechezkel» j b n) (y : ¬a) : (participant «rav-zutra-b-tuviah» = true ∧
     participant «king-david» = true) ∧
    (b ∧ j<n ∧ candidate «rav-yehudah-b-yechezkel» j b n) := by
  refine ⟨by decide, ?_⟩
  unfold candidate at *
  grind

end Talmud.LastWords
