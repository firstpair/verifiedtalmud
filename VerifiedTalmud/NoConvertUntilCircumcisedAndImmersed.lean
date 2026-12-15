import VerifiedTalmud.Catalog
/-! 46b:5–6. By reasoning: had they not immersed, with what did they enter under the wings of the Divine Presence? The first flag marks circumcision, the second immersion. Rabbi Ḥiyya bar Abba said in Rabbi Yoḥanan’s name that he is never a convert until he is both circumcised and immersed. -/
namespace Talmud.NoConvertUntilCircumcisedAndImmersed
open Catalog

def paragraph5 : List String := ["ורבי", "יהושע", "טבילה", "באמהות", "מנלן", "סברא", "הוא", "דאם", "כן", "במה", "נכנסו", "תחת", "כנפי", "השכינה"]
def paragraph6 : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "לעולם", "אינו", "גר", "עד", "שימול", "ויטבול", "פשיטא", "יחיד", "ורבים", "הלכה", "כרבים"]

def words : List String := paragraph5 ++ paragraph6
abbrev enteredUnderWings (immersed : Bool) : Bool := immersed
abbrev isConvert (circumcised immersed : Bool) : Bool := circumcised && immersed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 1 = ["יהושע"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 15).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["במה", "נכנסו", "תחת", "כנפי"]) ∧
    (enteredUnderWings true = true ∧ enteredUnderWings false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 6 = ["לעולם", "אינו", "גר", "עד", "שימול", "ויטבול"]) ∧
    (isConvert true i = i ∧ isConvert false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.NoConvertUntilCircumcisedAndImmersed
