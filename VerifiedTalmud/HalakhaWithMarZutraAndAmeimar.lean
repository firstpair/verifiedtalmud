import VerifiedTalmud.Catalog
/-! 156a:9–10. The halakha follows Mar Zutra, Ameimar, and Rav Naḥman citing Shmuel in all these cases: three rulings. Methods are numbered 1 money, 2 document, 3 possession, 4 pulling. Land is acquired by the first three, movable property only by pulling. Rabbi Elazar of the mishna is the Tanna Rabbi Elazar ben Shamua. -/
namespace Talmud.HalakhaWithMarZutraAndAmeimar
open Catalog

def paragraph9 : List String := ["והלכתא", "כמר", "זוטרא", "והלכתא", "כאמימר", "והלכתא", "כרב", "נחמן", "אמר", "שמואל", "בכולהו:"]
def paragraph10 : List String := ["מתני׳", "המחלק", "נכסיו", "על", "פיו", "ר'", "אלעזר", "אומר", "אחד", "בריא", "ואחד", "מסוכן", "נכסים", "שיש", "להן", "אחריות", "נקנין", "בכסף", "ובשטר", "ובחזקה", "ושאין", "להן", "אחריות", "אין", "נקנין", "אלא", "במשיכה"]

def words : List String := paragraph9 ++ paragraph10
abbrev halakhaFollows : List Person := [«mar-zutra», «amemar», «rav-nachman-b-yaakov»]
abbrev acquiredBy (landed : Bool) (method : Nat) : Bool := if landed then decide (1 ≤ method ∧ method ≤ 3) else method == 4

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["כמר", "זוטרא"]) else
  if p = «amemar» then decide ((words.drop 4).take 1 = ["כאמימר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 2 = ["כרב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["שמואל"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 17).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 5 = ["והלכתא", "כמר", "זוטרא", "והלכתא", "כאמימר"]) ∧
    (halakhaFollows.length = 3 ∧ halakhaFollows.contains «mar-zutra» = true ∧ halakhaFollows.contains «amemar» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-zutra» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 27).take 4 = ["נקנין", "בכסף", "ובשטר", "ובחזקה"]) ∧
    (acquiredBy true 1 = true ∧ acquiredBy true 4 = false ∧ acquiredBy false 4 = true ∧ acquiredBy false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaWithMarZutraAndAmeimar
