import VerifiedTalmud.Catalog
/-! 56a:1–3. Euphemism. Rend. -/
namespace Talmud.YoseStrikesYose
open Catalog

def paragraph1 : List String := ["בכל", "יום", "דנין", "את", "העדים", "בכינוי", "יכה", "יוסי", "את", "יוסי"]
def paragraph2 : List String := ["נגמר", "הדין", "לא", "הורגין", "בכינוי", "אלא", "מוציאין", "כל", "אדם", "לחוץ", "שואלין", "את", "הגדול", "שביניהן", "ואומר", "לו", "אמור", "מה", "ששמעת", "בפירוש", "והוא", "אומר", "והדיינין", "עומדין", "על", "רגליהן", "וקורעין", "ולא", "מאחין"]
def paragraph3 : List String := ["והשני", "אומר", "אף", "אני", "כמוהו", "והשלישי", "אומר", "אף", "אני", "כמוהו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev euphemism5206 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 8 = ["דנין", "את", "העדים", "בכינוי", "יכה", "יוסי", "את", "יוסי"]) ∧
    (euphemism5206 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 7 = ["והדיינין", "עומדין", "על", "רגליהן", "וקורעין", "ולא", "מאחין"]) ∧
    (euphemism5206 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseStrikesYose
