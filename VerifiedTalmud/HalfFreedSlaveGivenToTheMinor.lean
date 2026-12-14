import VerifiedTalmud.Catalog
/-! 40a:15–16. He transferred it to his minor son; Rav Yosef son of Rava sent the case to Rav Pappa. The flag marks the minor. For a minor drawn to money we appoint a guardian, who frees the slave and takes his value; the second flag marks being drawn to money. -/
namespace Talmud.HalfFreedSlaveGivenToTheMinor
open Catalog

def paragraph15 : List String := ["ההוא", "עבדא", "דבי", "תרי", "קם", "חד", "מינייהו", "ושחרריה", "לפלגיה", "אמר", "אידך", "השתא", "שמעי", "בי", "רבנן", "ומפסדו", "ליה", "מינאי", "אזל", "אקנייה", "לבנו", "קטן"]
def paragraph16 : List String := ["שלחה", "רב", "יוסף", "בריה", "דרבא", "לקמיה", "דרב", "פפא", "שלח", "ליה", "כאשר", "עשה", "כן", "יעשה", "לו", "גמולו", "ישיב", "לו", "בראשו", "אנן", "קים", "לן", "בינוקא", "דמקרבא", "דעתיה", "לגבי", "זוזי", "מוקמינן", "ליה", "אפוטרופוס"]

def words : List String := paragraph15 ++ paragraph16
abbrev minorAsGuardian (minor drawnToMoney : Bool) := minor && drawnToMoney

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-rava» then decide ((words.drop 24).take 3 = ["יוסף", "בריה", "דרבא"]) else
  if p = «rav-pappa» then decide ((words.drop 28).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yosef-b-rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 18).take 4 = ["אזל", "אקנייה", "לבנו", "קטן"]) ∧
    (minorAsGuardian true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yosef-b-rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 44).take 8 = ["בינוקא", "דמקרבא", "דעתיה", "לגבי", "זוזי", "מוקמינן", "ליה", "אפוטרופוס"]) ∧
    (minorAsGuardian m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HalfFreedSlaveGivenToTheMinor
