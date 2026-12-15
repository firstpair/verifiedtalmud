import VerifiedTalmud.Catalog
/-! 6a:3–6. Represent permission to eat and to burn, respectively. Neither certainty is present in either suspended case. Compare the narrow reading with the additional route through a person who touched the bed or seat. -/
namespace Talmud.SuspendedTerumaAndIndirectContact
open Catalog

def paragraph3 : List String := ["הרואה", "כתם", "מטמאה", "למפרע", "ומה", "היא", "מטמאה", "אוכלין", "ומשקין", "משכבות", "ומושבות", "וכלי", "חרס", "המוקף", "צמיד", "פתיל", "ומקולקלת", "למנינה", "ומטמאה", "את", "בועלה", "ואינה", "מונה", "אלא", "משעה", "שראתה"]
def paragraph4 : List String := ["וזה", "וזה", "תולין", "לא", "אוכלין", "ולא", "שורפין"]
def paragraph5 : List String := ["ורבא", "אי", "שמיע", "ליה", "מתניתא", "לימא", "מתניתא", "ואי", "לא", "שמיע", "ליה", "מתניתא", "קל", "וחומר", "מנא", "ליה"]
def paragraph6 : List String := ["לעולם", "שמיע", "ליה", "מתניתא", "ואי", "ממתניתא", "הוה", "אמינא", "או", "אדם", "או", "בגדים", "אבל", "אדם", "ובגדים", "לא", "משום", "הכי", "קאמר", "ק\"ו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev disposition (certainPure certainImpure : Bool) := (certainPure,certainImpure)
abbrev garments (direct person stronger : Bool) := direct || (person && stronger)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 33).take 1 = ["ורבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["הרואה", "כתם", "מטמאה", "למפרע"] ∧
     (words.drop 26).take 7 = ["וזה", "וזה", "תולין", "לא", "אוכלין", "ולא", "שורפין"]) ∧
    (disposition false false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 33).take 7 = ["ורבא", "אי", "שמיע", "ליה", "מתניתא", "לימא", "מתניתא"] ∧
     (words.drop 57).take 12 = ["או", "אדם", "או", "בגדים", "אבל", "אדם", "ובגדים", "לא", "משום", "הכי", "קאמר", "ק\"ו"]) ∧
    (garments d p true ≠ garments d p false ↔ d = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.SuspendedTerumaAndIndirectContact
