import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 25b:8–9. The first flag marks the water libation, the second the festival of Sukkot. Plain Rabbi Elazar, written א״ר אלעזר, is taken as Rabbi Elazar ben Pedat. The first flag marks the upper deep, the second the lower; the upper is told to drip, the lower to flow. -/
namespace Talmud.DeepCallsToDeepAtTheLibation
open Catalog

def paragraph8 : List String := ["א\"ר", "אלעזר", "כשמנסכין", "את", "המים", "בחג", "תהום", "אומר", "לחבירו", "אבע", "מימיך", "קול", "שני", "ריעים", "אני", "שומע", "שנאמר", "(תהלים", "מב,", "ח)", "תהום", "אל", "תהום", "קורא", "לקול", "צנוריך", "וגו'"]
def paragraph9 : List String := ["אמר", "רבה", "לדידי", "חזי", "לי", "האי", "רידיא", "דמי", "לעיגלא", "(תלתא)", "ופירסא", "שפוותיה", "וקיימא", "בין", "תהומא", "תתאה", "לתהומא", "עילאה", "לתהומא", "עילאה", "א\"ל", "חשור", "מימיך", "לתהומא", "תתאה", "א\"ל", "אבע", "מימיך", "שנא'", "(שיר", "השירים", "ב,", "יב)", "הנצנים", "נראו", "בארץ", "וגו':"]

def words : List String := paragraph8 ++ paragraph9
abbrev deepCalls (waterLibation festival : Bool) := waterLibation && festival
abbrev holdsBack (upperDeep lowerDeep : Bool) := upperDeep && !lowerDeep

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["אלעזר", "כשמנסכין"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 27).take 3 = ["אמר", "רבה", "לדידי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ridya» then decide ((paragraph9.drop 6).take 1 = ["רידיא"]) else
  false

theorem textualCase (f : Bool) :
    (participant «ridya» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 20).take 4 = ["תהום", "אל", "תהום", "קורא"]) ∧
    (deepCalls true f = f)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (l : Bool) :
    (participant «ridya» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 48).take 2 = ["חשור", "מימיך"]) ∧
    (holdsBack true l = !l)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DeepCallsToDeepAtTheLibation
