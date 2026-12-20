import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 40b:20, 40b:25. Rabbi Zeira and Rabbi Ila give the two definitions without individual assignment. Under the suggested reconciliation only the qualified term can denote intact windfalls. Those retain the tree blessing for purposes of the objection. The alternate discussion asks whether two different expressions identify different things. In the reconciliation the two extension tests differ exactly under the windfall reading of the qualified form. The other reading faces a difficulty there. -/
namespace Talmud.DatesCarriedByTheWind
open Catalog

def paragraph20 : List String := ["איכא", "דאמרי", "בשלמא", "למאן", "דאמר", "בושלי", "כמרא", "היינו", "דמברכינן", "עלייהו", "שהכל", "אלא", "למ\"ד", "תמרי", "דזיקא", "שהכל", "בורא", "פרי", "העץ", "מבעי", "ליה", "לברוכי"]
def paragraph25 : List String := ["איכא", "דאמרי"]
def context40bp17 : List String := ["ועל", "הנובלות:", "מאי", "נובלות", "ר'", "זירא", "ור'", "אילעא", "חד", "אמר", "בושלי", "כמרא", "וחד", "אמר", "תמרי", "דזיקא"]
def context40bp21 : List String := ["אלא", "בנובלות", "סתמא", "כ\"ע", "לא", "פליגי", "דבושלי", "כמרא", "נינהו", "כי", "פליגי", "בנובלות", "תמרה", "דתנן", "הקלין", "שבדמאי", "השיתין", "והרימין", "והעוזרדין", "בנות", "שוח", "ובנות", "שקמה", "וגופנין", "ונצפה", "ונובלות", "תמרה"]
def context41ap1 : List String := ["בשלמא", "למ\"ד", "תמרי", "דזיקא", "היינו", "דהכא", "קרי", "לה", "נובלות", "סתמא", "והתם", "קרי", "לה", "תמרה", "אלא", "למ\"ד", "בושלי", "כמרא", "ניתני", "אידי", "ואידי", "נובלות", "תמרה", "או", "אידי", "ואידי", "נובלות", "סתמא", "קשיא:"]
def words : List String := paragraph20 ++ paragraph25

def tree (qualified windReading : Bool) := qualified && windReading
def differentTerms (plain qualified : Bool) := plain != qualified

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context40bp17.drop 5).take 1 = ["זירא"]) else
  if p = «rabbi-ilaa» then decide ((context40bp17.drop 7).take 1 = ["אילעא"]) else
  false

theorem blessing (wind qualified : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (context40bp21.drop 0).take 9 = ["אלא", "בנובלות", "סתמא", "כ\"ע", "לא", "פליגי", "דבושלי", "כמרא", "נינהו"] ∧
     (words.drop 15).take 7 = ["שהכל", "בורא", "פרי", "העץ", "מבעי", "ליה", "לברוכי"]) ∧
    (tree false wind = false ∧ (tree qualified true ≠ tree qualified false ↔ qualified = true)) := by
  refine ⟨by decide, ?_⟩
  cases wind <;> cases qualified <;> decide

theorem language (wind : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (context40bp21.drop 0).take 9 = ["אלא", "בנובלות", "סתמא", "כ\"ע", "לא", "פליגי", "דבושלי", "כמרא", "נינהו"] ∧
     (context41ap1.drop 18).take 11 = ["ניתני", "אידי", "ואידי", "נובלות", "תמרה", "או", "אידי", "ואידי", "נובלות", "סתמא", "קשיא:"] ∧
     (words.drop 22).take 2 = ["איכא", "דאמרי"]) ∧
    (differentTerms (tree false wind) (tree true wind) = wind) := by
  refine ⟨by decide, ?_⟩
  cases wind <;> decide

end Talmud.DatesCarriedByTheWind
