import VerifiedTalmud.Catalog
/-! 30b:1–2. The flags mark that the Torah is lenient with the slave and that both readings are possible. Abaye answers that the Torah’s leniency decides the reading. The flags mark that the master eats fine bread and that the slave does. “With you” forbids the master better food than the slave. -/
namespace Talmud.MasterAcquiredForHimself
open Catalog

def paragraph1 : List String := ["הריני", "כבן", "עזאי", "בשוקי", "טבריא", "אמר", "ליה", "ההוא", "מרבנן", "לאביי", "איכא", "למידרשינהו", "לקולא", "ואיכא", "למידרשינהו", "לחומרא", "ממאי", "דלקולא", "אימא", "לחומרא"]
def paragraph2 : List String := ["לא", "סלקא", "דעתיך", "מדאקיל", "רחמנא", "גביה", "דתניא", "(דברים", "טו,", "טז)", "כי", "טוב", "לו", "עמך", "עמך", "במאכל", "עמך", "במשתה", "שלא", "תהא", "אוכל", "פת", "נקיה", "והוא", "אוכל", "פת", "קיבר", "אתה", "שותה", "יין", "ישן", "והוא", "שותה", "יין", "חדש", "אתה", "ישן", "על", "גבי", "מוכין", "והוא", "ישן", "על", "גבי", "קרקע", "מיכן", "אמרו", "הקונה", "עבד", "עברי", "כקונה", "אדון", "לעצמו"]

def words : List String := paragraph1 ++ paragraph2
abbrev readLeniently (torahLenient bothPossible : Bool) : Bool := torahLenient && bothPossible
abbrev equalTreatment (masterFine slaveFine : Bool) : Bool := !masterFine || slaveFine

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 0).take 3 = ["הריני", "כבן", "עזאי"]) else
  if p = «abaye» then decide ((words.drop 7).take 3 = ["ההוא", "מרבנן", "לאביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 6 = ["לא", "סלקא", "דעתיך", "מדאקיל", "רחמנא", "גביה"]) ∧
    (readLeniently true true = true ∧ readLeniently false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (m s : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 9 = ["שלא", "תהא", "אוכל", "פת", "נקיה", "והוא", "אוכל", "פת", "קיבר"]) ∧
    (equalTreatment true false = false ∧ equalTreatment m true = true ∧ equalTreatment false s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.MasterAcquiredForHimself
