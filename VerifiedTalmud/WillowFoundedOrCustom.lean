import VerifiedTalmud.Catalog
/-! 44a:9–10. True records an institution and false a custom. The assignment follows the statement Rabbi Abbahu reports from Rabbi Yoḥanan. Rabbi Zeira cites Rabbi Yoḥanan’s report from Rabbi Neḥunya that the willow is a law from Sinai. The answer is that it was forgotten and then instituted again. -/
namespace Talmud.WillowFoundedOrCustom
open Catalog

def paragraph9 : List String := ["אתמר", "ר'", "יוחנן", "ור'", "יהושע", "בן", "לוי", "חד", "אמר", "ערבה", "יסוד", "נביאים", "וחד", "אמר", "(ערבה)", "מנהג", "נביאים", "תסתיים", "דר'", "יוחנן", "הוא", "דאמר", "יסוד", "נביאים", "דא\"ר", "אבהו", "א\"ר", "יוחנן", "ערבה", "יסוד", "נביאים", "הוא", "תסתיים"]
def paragraph10 : List String := ["א\"ל", "ר'", "זירא", "לר'", "אבהו", "מי", "א\"ר", "יוחנן", "הכי", "והא\"ר", "יוחנן", "משום", "ר'", "נחוניא", "איש", "בקעת", "בית", "חורתן", "עשר", "נטיעות", "ערבה", "וניסוך", "המים", "הלכה", "למשה", "מסיני", "(דניאל", "ד,", "טז)", "אשתומם", "כשעה", "חדא", "ואמר", "שכחום", "וחזרו", "ויסדום"]

def words : List String := paragraph9 ++ paragraph10
abbrev saysFounded (p : Person) : Option Bool := if p = «rabbi-yochanan-b-napacha» then some true else if p = «rabbi-yehoshua-b-levi» then some false else none
abbrev foundedByProphets (fromSinai forgotten : Bool) := !fromSinai || forgotten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 4).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 25).take 1 = ["אבהו"]) else
  if p = «rav-zera» then decide ((words.drop 35).take 1 = ["זירא"]) else
  if p = «nehunya-valley-beit-hortan» then decide ((words.drop 46).take 5 = ["נחוניא", "איש", "בקעת", "בית", "חורתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «nehunya-valley-beit-hortan» = true ∧
     (words.drop 28).take 5 = ["ערבה", "יסוד", "נביאים", "הוא", "תסתיים"]) ∧
    (saysFounded «rabbi-yochanan-b-napacha» = some true ∧ saysFounded «rabbi-yehoshua-b-levi» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «nehunya-valley-beit-hortan» = true ∧
     (words.drop 66).take 3 = ["שכחום", "וחזרו", "ויסדום"]) ∧
    (foundedByProphets true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WillowFoundedOrCustom
