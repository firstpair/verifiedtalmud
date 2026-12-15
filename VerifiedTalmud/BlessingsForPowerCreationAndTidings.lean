import VerifiedTalmud.Catalog
/-! 54a:2–3. Blessing 1 is “Whose strength and might fill the world”, 2 “Who makes the work of creation”. First flag: a feature of nature such as mountains or seas; second: a manifestation of power such as thunder or lightning. Rabbi Yehuda (the Tanna rabbi-yehudah-b-ilai) adds a special blessing for the Great Sea. Blessing 1 is “Who is good and does good”, 2 “the true Judge”. First flag: the news is rain or good tidings; second: it is bad tidings. -/
namespace Talmud.BlessingsForPowerCreationAndTidings
open Catalog

def paragraph2 : List String := ["על", "הזיקין", "ועל", "הזועות", "ועל", "הרעמים", "ועל", "הרוחות", "ועל", "הברקים", "אומר", "ברוך", "שכחו", "וגבורתו", "מלא", "עולם", "על", "ההרים", "ועל", "הגבעות", "ועל", "הימים", "ועל", "הנהרות", "ועל", "המדברות", "אומר", "ברוך", "עושה", "בראשית", "רבי", "יהודה", "אומר", "הרואה", "את", "הים", "הגדול", "אומר", "ברוך", "שעשה", "את", "הים", "הגדול", "בזמן", "שרואהו", "לפרקים"]
def paragraph3 : List String := ["על", "הגשמים", "ועל", "בשורות", "טובות", "אומר", "ברוך", "הטוב", "והמטיב", "על", "בשורות", "רעות", "אומר", "ברוך", "דיין", "האמת", "בנה", "בית", "חדש", "וקנה", "כלים", "חדשים", "אומר", "ברוך", "שהחיינו", "וקיימנו", "והגיענו", "לזמן", "הזה", "מברך", "על", "הרעה", "מעין", "על", "הטובה", "ועל", "הטובה", "מעין", "על", "הרעה"]

def words : List String := paragraph2 ++ paragraph3
abbrev blessing (natural power : Bool) : Nat := if power then 1 else if natural then 2 else 0
abbrev newsBlessing (rain bad : Bool) : Nat := if bad then 2 else if rain then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 8 = ["ועל", "הברקים", "אומר", "ברוך", "שכחו", "וגבורתו", "מלא", "עולם"]) ∧
    (blessing n true = 1 ∧ blessing true false = 2) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 55).take 7 = ["על", "בשורות", "רעות", "אומר", "ברוך", "דיין", "האמת"]) ∧
    (newsBlessing r true = 2 ∧ newsBlessing true false = 1) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BlessingsForPowerCreationAndTidings
