import VerifiedTalmud.Catalog
/-! 34a:2–3. Rav Yehuda reports this in Shmuel’s name, and Rabbah bar Avuha too; read as plural, the verse speaks of pure teruma and teruma in doubt. Reish Lakish and Rav Naḥman are abbreviated in the Hebrew and are not linked. The first flag marks the plural reading, held by the tanna whose name is abbreviated; the second marks teruma known to be pure. Rabbi Yehoshua reads the word as singular and guards only pure teruma. -/
namespace Talmud.MyTerumotPluralOrSingular
open Catalog

def paragraph2 : List String := ["הכא", "בקראי", "פליגי", "דאמר", "רב", "יהודה", "אמר", "שמואל", "וכן", "אמר", "ר\"ל", "וכן", "אמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "(במדבר", "יח,", "ח)", "ואני", "הנה", "נתתי", "לך", "את", "משמרת", "תרומתי"]
def paragraph3 : List String := ["ר\"א", "סבר", "בשתי", "תרומות", "הכתוב", "מדבר", "אחת", "תרומ'", "טהורה", "ואחת", "תרומ'", "תלויה", "ואמר", "רחמנא", "עביד", "לה", "שימור", "ורבי", "יהושע", "תרומתי", "כתיב"]

def words : List String := paragraph2 ++ paragraph3
abbrev terumotCount (plural : Bool) : Nat := if plural then 2 else 1
abbrev guarded (readPlural pure : Bool) : Bool := pure || readPlural

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 15).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 46).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 21).take 7 = ["ואני", "הנה", "נתתי", "לך", "את", "משמרת", "תרומתי"]) ∧
    (terumotCount true = 2 ∧ terumotCount false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 45).take 4 = ["ורבי", "יהושע", "תרומתי", "כתיב"]) ∧
    (guarded false p = p ∧ guarded true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MyTerumotPluralOrSingular
