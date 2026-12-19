import VerifiedTalmud.Catalog
/-! 47b:8. Within a pair containing one firstborn claimant, Rabbi Yannai allows combined representation after an initial identification. The document does not create that prior recognition. Apply the distinction to Rabbi Yirmeya’s reading. For a pair never identifiable at birth, adding a document cannot change the result. -/
namespace Talmud.AuthorityForAnUncertainFirstborn
open Catalog

def words : List String := ["ולכתבו", "הרשאה", "להדדי", "וכי", "תימא", "מתני'", "שלא", "בהרשאה", "הא", "מוקמינן", "לה", "קמן", "דבהרשאה"]

def context47bp7 : List String := ["אמר", "רבי", "ירמיה", "לא", "נצרכא", "אלא", "לבא", "אחריו", "וה\"ק", "בכור", "לכהן", "והבא", "אחריו", "אין", "בכור", "לנחלה"]
def context47bp9 : List String := ["מסייע", "ליה", "לרבי", "ינאי", "דא\"ר", "ינאי", "הוכרו", "ולבסוף", "נתערבו", "כותבין", "הרשאה", "זה", "לזה"]
def context47bp10 : List String := ["לא", "הוכרו", "ובסוף", "נתערבו", "אין", "כותבין", "הרשאה", "זה", "לזה:"]
def canCollect (knownAtBirth mixed written : Bool) := !mixed || (knownAtBirth && written)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context47bp7.drop 0).take 3 = ["אמר", "רבי", "ירמיה"]) else
  if p = «rabbi-yannai» then decide ((context47bp9.drop 4).take 9 = ["דא\"ר", "ינאי", "הוכרו", "ולבסוף", "נתערבו", "כותבין", "הרשאה", "זה", "לזה"]) else
  false

theorem textualCase (known written : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 3 = ["ולכתבו", "הרשאה", "להדדי"]) ∧
    (((context47bp10.drop 0).take 9 = ["לא", "הוכרו", "ובסוף", "נתערבו", "אין", "כותבין", "הרשאה", "זה", "לזה:"]) ∧ (canCollect known true written = true ↔ known = true ∧ written = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases known <;> cases written <;> decide

theorem consequence (known mixed : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 3).take 5 = ["וכי", "תימא", "מתני'", "שלא", "בהרשאה"] ∧
     (words.drop 8).take 5 = ["הא", "מוקמינן", "לה", "קמן", "דבהרשאה"]) ∧
    (((context47bp7.drop 11).take 5 = ["והבא", "אחריו", "אין", "בכור", "לנחלה"] ∧ (context47bp10.drop 0).take 9 = ["לא", "הוכרו", "ובסוף", "נתערבו", "אין", "כותבין", "הרשאה", "זה", "לזה:"]) ∧ (canCollect known mixed false ≠ canCollect known mixed true ↔ known = true ∧ mixed = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases known <;> cases mixed <;> decide

end Talmud.AuthorityForAnUncertainFirstborn
