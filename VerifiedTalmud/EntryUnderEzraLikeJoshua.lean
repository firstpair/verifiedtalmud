import VerifiedTalmud.Catalog
/-! 32b:10–11. The comparison yields counting Sabbatical and Jubilee years and sanctifying walled cities. Three matters are named in the previous paragraph. The comparison carries all of them over. -/
namespace Talmud.EntryUnderEzraLikeJoshua
open Catalog

def paragraph10 : List String := ["אלא", "מקיש", "ביאתם", "בימי", "עזרא", "לביאתם", "בימי", "יהושע", "מה", "ביאתם", "בימי", "יהושע", "מנו", "שמיטין", "ויובלות", "וקדשו", "ערי", "חומה", "אף", "ביאתן", "בימי", "עזרא", "מנו", "שמיטין", "ויובלות", "וקדשו", "ערי", "חומה"]
def paragraph11 : List String := ["ואומר", "(דברים", "ל,", "ה)", "והביאך", "ה'", "אלהיך", "אל", "הארץ", "אשר", "ירשו", "אבותיך", "וירשתה", "מקיש", "ירושתך", "לירושת", "אבותיך", "מה", "ירושת", "אבותיך", "בחידוש", "כל", "דברים", "הללו", "אף", "ירושתך", "בחידוש", "כל", "דברים", "הללו"]

def words : List String := paragraph10 ++ paragraph11
abbrev comparedTo (p : Person) : Option Person := if p = «ezra» then some «joshua» else none

def inPassage (p : Person) : Bool :=
  if p = «ezra» then decide ((words.drop 4).take 1 = ["עזרא"]) else
  if p = «joshua» then decide ((words.drop 7).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «ezra» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 1).take 7 = ["מקיש", "ביאתם", "בימי", "עזרא", "לביאתם", "בימי", "יהושע"]) ∧
    (comparedTo «ezra» = some «joshua») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (fathers yours : Nat) :
    (inPassage «ezra» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 45).take 13 = ["מה", "ירושת", "אבותיך", "בחידוש", "כל", "דברים", "הללו", "אף", "ירושתך", "בחידוש", "כל", "דברים", "הללו"]) ∧
    (fathers = 3 → yours = fathers → yours = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EntryUnderEzraLikeJoshua
