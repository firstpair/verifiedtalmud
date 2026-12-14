import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10a:8. The flags mark Rabbi Yitzḥak’s verse “whoever is of a willing heart” and Ḥananya’s verse “I have sworn and fulfilled it.” Either suffices to give the annulment some support. Rabbi Yehoshua is named only as Ḥananya’s uncle. One from Exodus 35:5 and one from Psalms 119:106. -/
namespace Talmud.TwoVersesForAnnullingVows
open Catalog

def words : List String := ["ר'", "יצחק", "אומר", "יש", "להם", "על", "מה", "שיסמכו", "שנאמר", "(שמות", "לה,", "ה)", "כל", "נדיב", "לבו", "חנניה", "בן", "אחי", "רבי", "יהושע", "אומר", "יש", "להם", "על", "מה", "שיסמכו", "שנאמר", "(תהלים", "קיט,", "קו)", "נשבעתי", "ואקיימה", "לשמור", "משפטי", "צדקך"]

abbrev hasSupport (willingHeart swornAndFulfilled : Bool) : Bool := willingHeart || swornAndFulfilled
abbrev verses (a b : Nat) : Nat := a + b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 4 = ["יצחק", "אומר", "יש", "להם"]) else
  if p = «hananyah-nephew-of-rabbi-yehoshua» then decide ((words.drop 15).take 5 = ["חנניה", "בן", "אחי", "רבי", "יהושע"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 18).take 3 = ["רבי", "יהושע", "אומר"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 3 = ["כל", "נדיב", "לבו"] ∧
     (words.drop 30).take 2 = ["נשבעתי", "ואקיימה"]) ∧
    (hasSupport w s = true ↔ w = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 6 = ["יש", "להם", "על", "מה", "שיסמכו", "שנאמר"]) ∧
    (a = 1 → b = 1 → verses a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold verses
  omega

end Talmud.TwoVersesForAnnullingVows
