import VerifiedTalmud.Catalog
/-! 33b:11–12. Behind the two flags of the camps of Judah and Reuben: one each, two. On the day of the crossing it went first. At the crossing of the Jordan, when they circled Jericho, and when they returned it to its place: three. Rabbi Yosei is the Tanna Rabbi Yose ben Ḥalafta. -/
namespace Talmud.ArkAtTheJordanAndThreeCarryings
open Catalog

def paragraph11 : List String := ["תנו", "רבנן", "כיצד", "עברו", "ישראל", "את", "הירדן", "בכל", "יום", "ארון", "נוסע", "אחר", "שני", "דגלים", "והיום", "נסע", "תחילה", "שנאמר", "(יהושע", "ג,", "יא)", "הנה", "ארון", "הברית", "אדון", "כל", "הארץ", "עובר", "לפניכם", "בכל", "יום", "ויום", "לוים", "נושאין", "את", "הארון", "והיום", "נשאוהו", "כהנים", "שנאמר", "(יהושע", "ג,", "יג)", "והיה", "כנוח", "כפות", "רגלי", "הכהנים", "נושאי", "ארון", "ה'", "וגו'"]
def paragraph12 : List String := ["תניא", "רבי", "יוסי", "אומר", "בשלשה", "מקומות", "נשאו", "כהנים", "את", "הארון", "כשעברו", "את", "הירדן", "וכשהסיבו", "את", "יריחו", "וכשהחזירוהו", "למקומו"]

def words : List String := paragraph11 ++ paragraph12
abbrev flagsBeforeArk (judah reuben : Nat) : Nat := judah + reuben
abbrev priestsCarried (jordan jericho returned : Nat) : Nat := jordan + jericho + returned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 53).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (j r : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 7 = ["בכל", "יום", "ארון", "נוסע", "אחר", "שני", "דגלים"]) ∧
    (j = 1 → r = 1 → flagsBeforeArk j r = 2) := by
  refine ⟨by decide, ?_⟩
  unfold flagsBeforeArk
  omega

theorem consequence (j c r : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 56).take 6 = ["בשלשה", "מקומות", "נשאו", "כהנים", "את", "הארון"]) ∧
    (j = 1 → c = 1 → r = 1 → priestsCarried j c r = 3) := by
  refine ⟨by decide, ?_⟩
  unfold priestsCarried
  omega

end Talmud.ArkAtTheJordanAndThreeCarryings
