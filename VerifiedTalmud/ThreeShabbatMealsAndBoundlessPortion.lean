import VerifiedTalmud.Catalog
/-! 118a:7–8. Rabbi Shimon ben Pazi, citing Rabbi Yehoshua ben Levi in the name of bar Kappara: the pangs of the Messiah, the judgment of Gehenna and the war of Gog and Magog. Borders are counted as 0 for a portion without boundaries. Rabbi Yosei is taken as the Tanna Rabbi Yosei ben Ḥalafta. -/
namespace Talmud.ThreeShabbatMealsAndBoundlessPortion
open Catalog

def paragraph7 : List String := ["א\"ר", "שמעון", "בן", "פזי", "א\"ר", "יהושע", "בן", "לוי", "משום", "בר", "קפרא", "כל", "המקיים", "שלש", "סעודות", "בשבת", "ניצול", "משלש", "פורעניות", "מחבלו", "של", "משיח", "ומדינה", "של", "גיהנם", "וממלחמת", "גוג", "ומגוג", "מחבלו", "של", "משיח", "כתיב", "הכא", "יום", "וכתיב", "התם", "(מלאכי", "ג,", "כג)", "הנה", "אנכי", "שולח", "לכם", "את", "אליה", "הנביא", "לפני", "בוא", "יום", "וגו'", "מדינה", "של", "גיהנם", "כתיב", "הכא", "יום", "וכתיב", "התם", "(צפניה", "א,", "טו)", "יום", "עברה", "היום", "ההוא", "ממלחמת", "גוג", "ומגוג", "כתיב", "הכא", "יום", "וכתיב", "התם", "(יחזקאל", "לח,", "יח)", "ביום", "בא", "גוג"]
def paragraph8 : List String := ["א\"ר", "יוחנן", "משום", "רבי", "יוסי", "כל", "המענג", "את", "השבת", "נותנין", "לו", "נחלה", "בלי", "מצרים", "שנאמר", "(ישעיהו", "נח,", "יד)", "אז", "תתענג", "על", "ה'", "והרכבתיך", "על", "במתי", "ארץ", "והאכלתיך"]

def words : List String := paragraph7 ++ paragraph8
abbrev rescuedFrom (meals : Nat) : Nat := if meals ≥ 3 then 3 else 0
abbrev portionBorders (delights : Bool) : Nat := if delights then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «bar-kappara» then decide ((words.drop 9).take 2 = ["בר", "קפרא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 80).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 83).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 8 = ["כל", "המקיים", "שלש", "סעודות", "בשבת", "ניצול", "משלש", "פורעניות"]) ∧
    (rescuedFrom 3 = 3 ∧ rescuedFrom 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 84).take 9 = ["כל", "המענג", "את", "השבת", "נותנין", "לו", "נחלה", "בלי", "מצרים"]) ∧
    (portionBorders true = 0 ∧ portionBorders false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeShabbatMealsAndBoundlessPortion
