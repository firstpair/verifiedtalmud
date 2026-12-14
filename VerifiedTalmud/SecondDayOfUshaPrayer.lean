import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32a:14–15. The flags mark agreement about blowing the shofar for the Kingship blessing and agreement about where the Sanctification of the Day is placed. He agrees only on the first. The first flag marks an Elul made full, which reading it as the festival’s second day would require. Rabbi Ḥanina bar Kahana says no full Elul is found from Ezra’s days on, so Rav Ḥisda reads “the second day” as the next year. -/
namespace Talmud.SecondDayOfUshaPrayer
open Catalog

def paragraph14 : List String := ["למימרא", "דרבי", "שמעון", "בן", "גמליאל", "כר'", "עקיבא", "ס\"ל", "והא", "אמר", "ר\"ע", "מלכיות", "עם", "קדושת", "היום", "אמר", "להו", "ורשב\"ג", "אומר", "קדושת", "היום", "עם", "הזכרונות", "אמר", "להו", "א\"ר", "זירא", "לומר", "שתוקעין", "למלכיות"]
def paragraph15 : List String := ["ליום", "השני", "ירד", "רבי", "חנינא", "מאי", "שני", "אילימא", "יו\"ט", "שני", "למימרא", "דעברוה", "לאלול", "והאמר", "רבי", "חנינא", "בר", "כהנא", "מימות", "עזרא", "ואילך", "לא", "מצינו", "אלול", "מעובר", "אמר", "רב", "חסדא", "מאי", "שני", "ליום", "שני", "לשנה", "הבאה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev agreesWithAkiva (aboutBlowing aboutPlacement : Bool) := aboutBlowing && !aboutPlacement
abbrev secondFestivalDay (elulMadeFull afterEzra : Bool) := elulMadeFull && !afterEzra

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 4 = ["דרבי", "שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 5).take 2 = ["כר'", "עקיבא"]) else
  if p = «rav-zera» then decide ((words.drop 26).take 2 = ["זירא", "לומר"]) else
  if p = «rabbi-hanina-b-kahana» then decide ((words.drop 44).take 4 = ["רבי", "חנינא", "בר", "כהנא"]) else
  if p = «ezra» then decide ((words.drop 48).take 2 = ["מימות", "עזרא"]) else
  if p = «rav-chisda» then decide ((words.drop 55).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (b p : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-hanina-b-kahana» = true ∧
     inPassage «ezra» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 27).take 3 = ["לומר", "שתוקעין", "למלכיות"]) ∧
    (agreesWithAkiva b p = true ↔ b = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-hanina-b-kahana» = true ∧
     inPassage «ezra» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 48).take 7 = ["מימות", "עזרא", "ואילך", "לא", "מצינו", "אלול", "מעובר"] ∧
     (words.drop 60).take 3 = ["ליום", "שני", "לשנה"]) ∧
    (secondFestivalDay e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SecondDayOfUshaPrayer
