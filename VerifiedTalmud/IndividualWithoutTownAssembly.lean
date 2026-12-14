import VerifiedTalmud.Catalog
/-! 30a:18–19. The first tanna exempts him always. Rabbi Yehuda exempts him only where the town has its assembly. Rav Huna bar Ḥinnana reports the ruling of Ḥiyya bar Rav. Rav Ḥiyya bar Avin confirms it from Shmuel’s practice. -/
namespace Talmud.IndividualWithoutTownAssembly
open Catalog

def paragraph18 : List String := ["גמ׳", "ר'", "יהודה", "היינו", "ת\"ק", "איכא", "בינייהו", "יחיד", "שלא", "בחבר", "עיר", "ת\"ק", "סבר", "פטור", "ור'", "יהודה", "סבר", "חייב"]
def paragraph19 : List String := ["א\"ר", "הונא", "בר", "חיננא", "אמר", "ר'", "חייא", "בר", "רב", "הלכה", "כר'", "יהודה", "שאמר", "משום", "ראב\"ע", "א\"ל", "רב", "חייא", "בר", "אבין", "שפיר", "קאמרת", "דאמר", "שמואל", "מימי", "לא", "מצלינא", "צלותא", "דמוספין", "ביחיד"]

def words : List String := paragraph18 ++ paragraph19
abbrev obligated (yehudaView assemblyInTown : Bool) := yehudaView && !assemblyInTown
abbrev support (p : Person) : Option Person := if p = «rav-huna-b-chinana» then some «rav-hiyya-b-rav» else if p = «rav-hiyya-b-avin» then some «shmuel-(amora)» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chinana» then decide ((words.drop 19).take 3 = ["הונא", "בר", "חיננא"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 24).take 4 = ["חייא", "בר", "רב", "הלכה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 3 = ["יהודה", "שאמר", "משום"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 34).take 4 = ["רב", "חייא", "בר", "אבין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 40).take 2 = ["דאמר", "שמואל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 4 = ["יחיד", "שלא", "בחבר", "עיר"]) ∧
    (obligated y false = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 42).take 6 = ["מימי", "לא", "מצלינא", "צלותא", "דמוספין", "ביחיד"]) ∧
    (support «rav-huna-b-chinana» = some «rav-hiyya-b-rav» ∧ support «rav-hiyya-b-avin» = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndividualWithoutTownAssembly
