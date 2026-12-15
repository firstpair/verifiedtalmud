import VerifiedTalmud.Catalog
/-! 94b:10–12. Compare the noun while keeping the opening verb and recipients fixed. Test only the explicit wording. The final exchange addresses what the listeners infer. -/
namespace Talmud.TheTwoMarketAnnouncements
open Catalog

def paragraph10 : List String := ["היכי", "מכרזינן", "אמר", "רב", "יצחק", "בר", "יוסף", "נפל", "בישרא", "לבני", "חילא"]
def paragraph11 : List String := ["ולימא", "נפל", "טריפתא", "לבני", "חילא", "לא", "זבני"]
def paragraph12 : List String := ["והא", "קמטעי", "להו", "אינהו", "הוא", "דקמטעו", "נפשייהו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev announced := paragraph10.drop 7
abbrev proposed := (paragraph11.drop 1).take 4

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 3).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     (words.drop 7).take 4 = ["נפל", "בישרא", "לבני", "חילא"] ∧
     (words.drop 12).take 4 = ["נפל", "טריפתא", "לבני", "חילא"]) ∧
    (announced = ["נפל","בישרא","לבני","חילא"] ∧ proposed = ["נפל","טריפתא","לבני","חילא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     (words.drop 16).take 2 = ["לא", "זבני"] ∧
     (words.drop 21).take 4 = ["אינהו", "הוא", "דקמטעו", "נפשייהו"]) ∧
    ("טריפתא" ∉ announced ∧ "טריפתא" ∈ proposed ∧ announced.drop 2 = proposed.drop 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoMarketAnnouncements
