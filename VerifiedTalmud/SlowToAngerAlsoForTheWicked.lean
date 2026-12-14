import VerifiedTalmud.Catalog
/-! 111a:12–13. The first flag marks the righteous and the second God’s view of the attribute. Moses proposed patience for the righteous; God answered: even for the wicked. Rabbi Ḥanina ben Gamla, who says Moses saw slow to anger, has no catalog entry. When Israel sinned, God reminded Moses of his own words: on that view the sinners get no patience. -/
namespace Talmud.SlowToAngerAlsoForTheWicked
open Catalog

def paragraph12 : List String := ["ר'", "חנינא", "בן", "גמלא", "אמר", "ארך", "אפים", "ראה", "ורבנן", "אמרי", "אמת", "ראה:", "תניא", "כמ\"ד", "ארך", "אפים", "ראה", "דתניא", "כשעלה", "משה", "למרום", "מצאו", "להקב\"ה", "שיושב", "וכותב", "ארך", "אפים", "אמר", "לפניו", "רבונו", "של", "עולם", "ארך", "אפים", "לצדיקים", "אמר", "לו", "אף", "לרשעים", "א\"ל", "רשעים", "יאבדו", "א\"ל", "השתא", "חזית", "מאי", "דמבעי", "לך"]
def paragraph13 : List String := ["כשחטאו", "ישראל", "אמר", "לו", "לא", "כך", "אמרת", "לי", "ארך", "אפים", "לצדיקים"]

def words : List String := paragraph12 ++ paragraph13
abbrev patience (righteous godsView : Bool) := righteous || godsView

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 18).take 2 = ["כשעלה", "משה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 35).take 4 = ["אמר", "לו", "אף", "לרשעים"]) ∧
    (patience r true = true ∧ patience r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 52).take 7 = ["לא", "כך", "אמרת", "לי", "ארך", "אפים", "לצדיקים"]) ∧
    (patience false false = false ∧ patience true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SlowToAngerAlsoForTheWicked
