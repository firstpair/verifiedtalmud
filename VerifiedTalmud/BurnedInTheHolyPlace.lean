import VerifiedTalmud.Catalog
/-! 24a:3–4. A sin offering is burned in the holy place, and he extends it to other disqualified most-holy offerings; the first flag marks the sin offering. “It shall not be eaten” is redundant for leftover inauguration meat itself, so it is applied elsewhere; the second flag marks that eating is already covered. The teacher, Rabbi Yonatan, is not named: the catalog’s rabbi-yonatan entry is the Tanna. -/
namespace Talmud.BurnedInTheHolyPlace
open Catalog

def paragraph3 : List String := ["והאי", "בקדש", "באש", "תשרף", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדרבי", "שמעון", "דתניא", "רבי", "שמעון", "אומר", "בקדש", "באש", "תשרף", "לימד", "על", "חטאת", "ששורפין", "אותה", "בקדש", "ואין", "לי", "אלא", "זו", "בלבד", "פסולי", "קדשי", "קדשים", "ואמורי", "קדשים", "קלים", "מנין", "תלמוד", "לומר", "(וכל)", "בקדש", "באש", "תשרף"]
def paragraph4 : List String := ["אמר", "ליה", "רבי", "יונתן", "רבך", "מהאי", "קרא", "קאמר", "לה", "(שמות", "כט,", "לד)", "ואם", "יותר", "מבשר", "המלואים", "ומן", "הלחם", "עד", "הבקר", "וגו'", "שאין", "תלמוד", "לומר", "לא", "יאכל", "ומה", "תלמוד", "לומר", "לא", "יאכל", "אם", "אינו", "ענין", "לגופיה", "דהא", "כתיב", "(שמות", "כט,", "לד)", "ושרפת", "את", "הנותר", "באש", "תנהו", "ענין", "לשאר", "איסורין", "שבתורה", "ואם", "אינו", "ענין", "לאכילה", "תנהו", "ענין", "לאיסור", "הנאה"]

def words : List String := paragraph3 ++ paragraph4
abbrev burnInHoly (sinOffering mostHolyDisqualified : Bool) := sinOffering || mostHolyDisqualified
abbrev extendsToAll (redundantForItself eatingCovered : Bool) := redundantForItself

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 4 = ["רבי", "שמעון", "אומר", "בקדש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 6 = ["לימד", "על", "חטאת", "ששורפין", "אותה", "בקדש"]) ∧
    (burnInHoly true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 64).take 5 = ["שאין", "תלמוד", "לומר", "לא", "יאכל"]) ∧
    (extendsToAll true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BurnedInTheHolyPlace
