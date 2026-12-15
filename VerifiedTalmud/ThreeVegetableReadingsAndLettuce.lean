import VerifiedTalmud.Catalog
/-! 39b:2–3. Count the references in the mishna, bar Kappara’s statement and the school of Shmuel in the second paragraph only. Identify the subject immediately following the three citations. Extra space because of later hardening is a proposed inference. -/
namespace Talmud.ThreeVegetableReadingsAndLettuce
open Catalog

def paragraph2 : List String := ["למימרא", "דירקות", "אלימא", "מזרעים", "והתנן", "כל", "מיני", "זרעים", "אין", "זורעין", "בערוגה", "אחת", "כל", "מיני", "ירקות", "זורעין", "בערוגה", "אחת", "מהו", "דתימא", "הני", "מרור", "מין", "זרעים", "נינהו", "קמ\"ל"]
def paragraph3 : List String := ["זרעים", "סלקא", "דעתך", "והא", "תנן", "ירקות", "ותני", "בר", "קפרא", "ירקות", "ותני", "דבי", "שמואל", "ירקות", "חזרת", "איצטריכא", "ליה", "ס\"ד", "אמינא", "הואיל", "וסופה", "להקשות", "ניתיב", "לה", "רווחא", "טפי"]

def words : List String := paragraph2 ++ paragraph3
abbrev witnesses := (paragraph3.take 14).filter (· == "ירקות")
abbrev specialCase := paragraph3[14]?

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 33).take 2 = ["בר", "קפרא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 38).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «bar-kappara» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 7 = ["כל", "מיני", "זרעים", "אין", "זורעין", "בערוגה", "אחת"] ∧
     (words.drop 29).take 11 = ["והא", "תנן", "ירקות", "ותני", "בר", "קפרא", "ירקות", "ותני", "דבי", "שמואל", "ירקות"]) ∧
    (witnesses = ["ירקות","ירקות","ירקות"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «bar-kappara» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 40).take 3 = ["חזרת", "איצטריכא", "ליה"] ∧
     (words.drop 45).take 7 = ["הואיל", "וסופה", "להקשות", "ניתיב", "לה", "רווחא", "טפי"]) ∧
    (specialCase = some "חזרת") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeVegetableReadingsAndLettuce
