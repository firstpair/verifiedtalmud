import VerifiedTalmud.Catalog
/-! 105b:9–10. Count Shmuel, Ameimar and Mar Ukva as one each. The flags record a small favour and that the man had a case before him. -/
namespace Talmud.FavoursThatDisqualifyAJudge
open Catalog

def paragraph9 : List String := ["כי", "הא", "דשמואל", "הוה", "עבר", "במברא", "אתא", "ההוא", "גברא", "יהיב", "ליה", "ידיה", "אמר", "ליה", "מאי", "עבידתיך", "אמר", "ליה", "דינא", "אית", "לי", "א\"ל", "פסילנא", "לך", "לדינא"]
def paragraph10 : List String := ["אמימר", "הוה", "יתיב", "וקא", "דאין", "דינא", "פרח", "גדפא", "ארישיה", "אתא", "ההוא", "גברא", "שקליה", "א\"ל", "מאי", "עבידתיך", "א\"ל", "דינא", "אית", "לי", "אמר", "ליה", "פסילנא", "לך", "לדינא", "מר", "עוקבא", "הוה", "שדי", "רוקא", "קמיה", "אתא", "ההוא", "גברא", "כסייה", "א\"ל", "מאי", "עבידתיך", "א\"ל", "דינא", "אית", "לי", "א\"ל", "פסילנא", "לך", "לדינא"]

def words : List String := paragraph9 ++ paragraph10
abbrev disqualified (favour litigant : Bool) := favour && litigant

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 4 = ["דשמואל", "הוה", "עבר", "במברא"]) else
  if p = «amemar» then decide ((words.drop 25).take 3 = ["אמימר", "הוה", "יתיב"]) else
  if p = «mar-ukva» then decide ((words.drop 50).take 4 = ["מר", "עוקבא", "הוה", "שדי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «amemar» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 47).take 9 = ["פסילנא", "לך", "לדינא", "מר", "עוקבא", "הוה", "שדי", "רוקא", "קמיה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «amemar» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 6).take 6 = ["אתא", "ההוא", "גברא", "יהיב", "ליה", "ידיה"]) ∧
    (disqualified f l = true ↔ f = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.FavoursThatDisqualifyAJudge
