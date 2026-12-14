import VerifiedTalmud.Catalog
/-! 47b:8–9. The flags say whether the verse requires a fresh taking, whether the incense is in his hands, and whether it was taken anew. The incense between his two cupped hands is in his hands but was not taken anew. Then the incense between the hands does not count. Rav Pappa’s dilemma is left unresolved. -/
namespace Talmud.IncenseBetweenTheHandfuls
open Catalog

def paragraph8 : List String := ["(בין", "הביניי\"ם", "פש\"ט", "ומח\"ץ", "ופז\"ר", "וחש\"ב", "בחפינ\"ת", "חביר\"ו", "סימן)", "בעי", "רב", "פפא", "בין", "הבינים", "של", "מלא", "חפניו", "מהו", "מאי", "קא", "מבעיא", "ליה", "אי", "גמר", "מלא", "מלא", "מהתם", "היינו", "הך"]
def paragraph9 : List String := ["רב", "פפא", "הכי", "בעי", "ליה", "מלא", "חפניו", "והביא", "בעינן", "והא", "איכא", "או", "דילמא", "ולקח", "והביא", "בעינן", "והא", "ליכא", "תיקו"]

def words : List String := paragraph8 ++ paragraph9
abbrev satisfied (needsFreshTaking presentInHands takenAnew : Bool) : Bool := presentInHands && (!needsFreshTaking || takenAnew)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 9).take 4 = ["בעי", "רב", "פפא", "בין"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 6 = ["בין", "הבינים", "של", "מלא", "חפניו", "מהו"]) ∧
    (satisfied false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 40).take 8 = ["או", "דילמא", "ולקח", "והביא", "בעינן", "והא", "ליכא", "תיקו"]) ∧
    (satisfied true true false = false ∧ satisfied true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncenseBetweenTheHandfuls
