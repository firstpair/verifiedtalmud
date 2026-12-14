import VerifiedTalmud.Catalog
/-! 23a:2–3. The first flag selects Rabbi Akiva’s rule, the second says the sukka could withstand an ordinary wind on land. Rabbi Akiva deems it fit regardless; Rabban Gamliel only if it is that sturdy. A wind blew and uprooted it, so it was not sturdy, and Rabban Gamliel asked him where his sukka was. -/
namespace Talmud.SukkaAtTheTopOfTheShip
open Catalog

def paragraph2 : List String := ["גמ׳", "מני", "מתניתין", "רבי", "עקיבא", "היא", "דתניא", "העושה", "סוכתו", "בראש", "הספינה", "רבן", "גמליאל", "פוסל", "ור\"ע", "מכשיר"]
def paragraph3 : List String := ["מעשה", "ברבן", "גמליאל", "ור\"ע", "שהיו", "באין", "בספינה", "עמד", "ר\"ע", "ועשה", "סוכה", "בראש", "הספינה", "למחר", "נשבה", "רוח", "ועקרתה", "אמר", "לו", "רבן", "גמליאל", "עקיבא", "היכן", "סוכתך"]

def words : List String := paragraph2 ++ paragraph3
abbrev fitOnShip (akivaRule withstandsLandWind : Bool) : Bool := akivaRule || withstandsLandWind
abbrev stillStanding (windBlew sturdy : Bool) : Bool := !windBlew || sturdy

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 11).take 3 = ["רבן", "גמליאל", "פוסל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 37).take 3 = ["עקיבא", "היכן", "סוכתך"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 7 = ["העושה", "סוכתו", "בראש", "הספינה", "רבן", "גמליאל", "פוסל"]) ∧
    (fitOnShip true w = true ∧ fitOnShip false false = false ∧ fitOnShip false true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 4 = ["למחר", "נשבה", "רוח", "ועקרתה"]) ∧
    (stillStanding true false = false ∧ stillStanding false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SukkaAtTheTopOfTheShip
