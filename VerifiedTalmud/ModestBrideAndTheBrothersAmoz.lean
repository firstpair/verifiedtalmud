import VerifiedTalmud.Catalog
/-! 10b:13–14. The flags mark that Amoz was the brother of King Amaziah and that Isaiah was Amoz’s son. Together they make Isaiah of royal descent, which the Gemara ties to Tamar’s modesty. The flags mark that she is a bride and that she is modest in her father-in-law’s house, as Tamar was. Rabbi Yonatan here is the Amora. -/
namespace Talmud.ModestBrideAndTheBrothersAmoz
open Catalog

def paragraph13 : List String := ["(א\"ר)", "לוי", "דבר", "זה", "מסורת", "בידינו", "מאבותינו", "אמוץ", "ואמציה", "אחים", "הוו", "מאי", "קמ\"ל"]
def paragraph14 : List String := ["כי", "הא", "דא\"ר", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "כל", "כלה", "שהיא", "צנועה", "בבית", "חמיה", "זוכה", "ויוצאין", "ממנה", "מלכים", "ונביאים", "מנלן", "מתמר", "דכתיב", "(בראשית", "לח,", "טו)", "ויראה", "יהודה", "ויחשבה", "לזונה", "כי", "כסתה", "פניה", "משום", "דכסתה", "פניה", "ויחשבה", "לזונה"]

def words : List String := paragraph13 ++ paragraph14
abbrev brothersOfKings (amozIsBrother prophetIsSon : Bool) : Bool := amozIsBrother && prophetIsSon
abbrev meritsKings (bride modest : Bool) : Bool := bride && modest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 1).take 1 = ["לוי"]) else
  if p = «amoz» then decide ((words.drop 7).take 1 = ["אמוץ"]) else
  if p = «amaziah» then decide ((words.drop 8).take 1 = ["ואמציה"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 16).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 21).take 1 = ["יונתן"]) else
  false

theorem textualCase (a p : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «amoz» = true ∧
     inPassage «amaziah» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 7).take 4 = ["אמוץ", "ואמציה", "אחים", "הוו"]) ∧
    (brothersOfKings a p = true ↔ a = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (b m : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «amoz» = true ∧
     inPassage «amaziah» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 22).take 7 = ["כל", "כלה", "שהיא", "צנועה", "בבית", "חמיה", "זוכה"]) ∧
    (meritsKings b m = true ↔ b = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

end Talmud.ModestBrideAndTheBrothersAmoz
