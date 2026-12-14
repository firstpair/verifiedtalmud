import VerifiedTalmud.Catalog
/-! 67b:20–21. One frog spawned and filled the land, as Rabbi Akiva also taught; the second flag marks spawning. The one frog whistled to the others and they came; the second flag marks the whistle. -/
namespace Talmud.OneFrogFilledEgypt
open Catalog

def paragraph20 : List String := ["(שמות", "ח,", "ב)", "ותעל", "הצפרדע", "ותכס", "את", "ארץ", "מצרים", "אמר", "ר'", "אלעזר", "צפרדע", "אחת", "היתה", "השריצה", "ומלאה", "כל", "ארץ", "מצרים"]
def paragraph21 : List String := ["כתנאי", "רבי", "עקיבא", "אומר", "צפרדע", "אחת", "היתה", "ומלאה", "כל", "ארץ", "מצרים", "אמר", "לו", "רבי", "אלעזר", "בן", "עזריה", "עקיבא", "מה", "לך", "אצל", "הגדה", "כלה", "מדברותיך", "ולך", "אצל", "נגעים", "ואהלות", "צפרדע", "אחת", "היתה", "שרקה", "להם", "והם", "באו:"]

def words : List String := paragraph20 ++ paragraph21
abbrev filledByOne (oneFrog spawned : Bool) := oneFrog && spawned
abbrev summonedByOne (oneFrog whistled : Bool) := oneFrog && whistled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 11).take 3 = ["אלעזר", "צפרדע", "אחת"]) else
  if p = «rabbi-akiva» then decide ((words.drop 21).take 3 = ["רבי", "עקיבא", "אומר"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 33).take 4 = ["רבי", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 12).take 5 = ["צפרדע", "אחת", "היתה", "השריצה", "ומלאה"]) ∧
    (filledByOne true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 51).take 3 = ["שרקה", "להם", "והם"]) ∧
    (summonedByOne true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OneFrogFilledEgypt
