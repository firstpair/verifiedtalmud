import VerifiedTalmud.Catalog
/-! 20b:11–12. Preserve the parenthesized attribution to Rabbi Yosei and compare the solar span with the explicit word day. The Rabbis align the prayer with the offering. Check only the day versus night distinction. -/
namespace Talmud.DaylightAndTheMusafAnalogy
open Catalog

def paragraph11 : List String := ["גמ׳", "מנלן", "דאמר", "קרא", "והימים", "האלה", "נזכרים", "ונעשים", "לקריאת", "ההלל", "דכתיב", "(תהלים", "קיג,", "ג)", "ממזרח", "שמש", "עד", "מבואו", "(רבי", "יוסי)", "אומר", "(תהלים", "קיח,", "כד)", "זה", "היום", "עשה", "ה'"]
def paragraph12 : List String := ["ולנטילת", "לולב", "דכתיב", "(ויקרא", "כג,", "מ)", "ולקחתם", "לכם", "ביום", "הראשון", "ולתקיעת", "שופר", "דכתיב", "(במדבר", "כט,", "א)", "יום", "תרועה", "יהיה", "לכם", "ולמוספין", "דכתיב", "(ויקרא", "כג,", "לז)", "דבר", "יום", "ביומו", "ולתפלת", "המוספין", "כמוספין", "שויוה", "רבנן"]

def words : List String := paragraph11 ++ paragraph12
abbrev solar := (paragraph11.drop 14).take 4
abbrev alternative := paragraph11.drop 24
abbrev musaf (day : Bool) := day
abbrev prayer (day : Bool) := musaf day

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 2 = ["(רבי", "יוסי)"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 4 = ["ממזרח", "שמש", "עד", "מבואו"] ∧
     (words.drop 18).take 3 = ["(רבי", "יוסי)", "אומר"] ∧
     (words.drop 24).take 4 = ["זה", "היום", "עשה", "ה'"]) ∧
    (solar = ["ממזרח","שמש","עד","מבואו"] ∧ alternative.take 2 = ["זה","היום"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 48).take 2 = ["ולמוספין", "דכתיב"] ∧
     (words.drop 53).take 3 = ["דבר", "יום", "ביומו"] ∧
     (words.drop 56).take 5 = ["ולתפלת", "המוספין", "כמוספין", "שויוה", "רבנן"]) ∧
    (prayer d = musaf d ∧ (prayer d = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DaylightAndTheMusafAnalogy
