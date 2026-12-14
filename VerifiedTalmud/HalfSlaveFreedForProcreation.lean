import VerifiedTalmud.Catalog
/-! 43b:5–6. The first flag says a woman is commanded to procreate, as Rabbi Yoḥanan ben Beroka holds; the second that she is half maidservant. On that reasoning the court compels her master to free her so that she may marry. Rabbi Yitzḥak is the Amora, identification assumed from the plain name. Men treated her as ownerless, so the court forced her emancipation whether or not women are commanded to procreate. The first flag is the commandment, the second the promiscuity. -/
namespace Talmud.HalfSlaveFreedForProcreation
open Catalog

def paragraph5 : List String := ["אמר", "רב", "הונא", "בר", "קטינא", "א\"ר", "יצחק", "מעשה", "באשה", "אחת", "שחציה", "שפחה", "וחציה", "בת", "חורין", "וכפו", "את", "רבה", "ועשאה", "בת", "חורין", "כמאן", "כר'", "יוחנן", "בן", "ברוקה", "דאמר", "על", "שניהם", "הוא", "אומר", "(בראשית", "א,", "כח)", "ויברך", "אותם", "אלהים", "ויאמר", "וגו'", "פרו", "ורבו", "ומלאו", "וגו'"]
def paragraph6 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "לא", "מנהג", "הפקר", "נהגו", "בה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev compelled (womanCommanded halfSlave : Bool) : Bool := womanCommanded && halfSlave
abbrev compelledForConduct (commanded promiscuous : Bool) : Bool := promiscuous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 4).take 3 = ["קטינא", "א\"ר", "יצחק"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 23).take 3 = ["יוחנן", "בן", "ברוקה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 43).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 15).take 6 = ["וכפו", "את", "רבה", "ועשאה", "בת", "חורין"]) ∧
    (compelled true true = true ∧ compelled false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 48).take 4 = ["לא", "מנהג", "הפקר", "נהגו"]) ∧
    (compelledForConduct c true = true ∧ compelledForConduct true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HalfSlaveFreedForProcreation
