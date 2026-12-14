import VerifiedTalmud.Catalog
/-! 26a:5–6. The first flag marks other women standing over her, the second Rabbi Meir’s view. He forbids it even with others present. On the Rabbis’ view it is permitted only when other women stand over her, not when the two are alone. -/
namespace Talmud.GentileMidwifeWithOthersPresent
open Catalog

def paragraph5 : List String := ["גמ׳", "ת\"ר", "בת", "ישראל", "לא", "תיילד", "את", "העובדת", "כוכבים", "מפני", "שמילדת", "בן", "לעבודת", "כוכבים", "ועובדת", "כוכבים", "לא", "תיילד", "את", "בת", "ישראל", "מפני", "שחשודין", "על", "שפיכות", "דמים", "דברי", "רבי", "מאיר"]
def paragraph6 : List String := ["וחכמים", "אומרים", "עובדת", "כוכבים", "מילדת", "את", "בת", "ישראל", "בזמן", "שאחרות", "עומדות", "על", "גבה", "אבל", "לא", "בינה", "לבינה", "ור\"מ", "אומר", "אפי'", "אחרות", "עומדות", "על", "גבה", "נמי", "לא", "דזימנין", "דמנחא", "ליה", "ידא", "אפותא", "וקטלא", "ליה", "ולא", "מתחזי"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayDeliver (othersPresent meirView : Bool) : Bool := othersPresent && !meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 27).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 7 = ["ועובדת", "כוכבים", "לא", "תיילד", "את", "בת", "ישראל"]) ∧
    (mayDeliver o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 37).take 5 = ["בזמן", "שאחרות", "עומדות", "על", "גבה"]) ∧
    (mayDeliver true false = true ∧ mayDeliver false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileMidwifeWithOthersPresent
