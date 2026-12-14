import VerifiedTalmud.Catalog
/-! 65b:9–12. The first flag marks raising by the zekhur method rather than by a skull; the second marks Shabbat. Rabbi Akiva cites three signs: the calm Sabbatyon River, the dead who do not rise, and the grave without smoke. The second sign is computed from the first rule. -/
namespace Talmud.NecromancerProvesTheSabbath
open Catalog

def paragraph9 : List String := ["ת\"ר", "בעל", "אוב", "אחד", "המעלה", "בזכורו", "ואחד", "הנשאל", "בגולגולת", "מה", "בין", "זה", "לזה", "מעלה", "בזכורו", "אינו", "עולה", "כדרכו", "ואינו", "עולה", "בשבת", "נשאל", "בגולגולת", "עולה", "כדרכו", "ועולה", "בשבת"]
def paragraph10 : List String := ["עולה", "להיכא", "סליק", "הא", "קמיה", "מנח", "אלא", "אימא", "עונה", "כדרכו", "ועונה", "בשבת"]
def paragraph11 : List String := ["ואף", "שאלה", "זו", "שאל", "טורנוסרופוס", "את", "ר\"ע", "אמר", "לו", "ומה", "יום", "מיומים", "אמר", "לו", "ומה", "גבר", "מגוברין", "א\"ל", "דמרי", "צבי", "שבת", "נמי", "דמרי", "צבי"]
def paragraph12 : List String := ["א\"ל", "הכי", "קאמינא", "לך", "מי", "יימר", "דהאידנא", "שבתא", "אמר", "לו", "נהר", "סבטיון", "יוכיח", "בעל", "אוב", "יוכיח", "קברו", "של", "אביו", "יוכיח", "שאין", "מעלה", "עשן", "בשבת", "אמר", "לו", "ביזיתו", "ביישתו", "וקיללתו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev deadAnswer (byZekhur shabbat : Bool) : Bool := !(byZekhur && shabbat)
abbrev shabbatShown (riverCalm deadStill graveNoSmoke : Bool) : Bool := riverCalm && deadStill && graveNoSmoke

def inPassage (p : Person) : Bool :=
  if p = «turnus-rufus» then decide ((words.drop 43).take 1 = ["טורנוסרופוס"]) else
  if p = «rabbi-akiva» then decide ((words.drop 45).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «turnus-rufus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 8 = ["מעלה", "בזכורו", "אינו", "עולה", "כדרכו", "ואינו", "עולה", "בשבת"]) ∧
    (deadAnswer true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «turnus-rufus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 76).take 3 = ["בעל", "אוב", "יוכיח"]) ∧
    (shabbatShown true (!deadAnswer true s) true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NecromancerProvesTheSabbath
