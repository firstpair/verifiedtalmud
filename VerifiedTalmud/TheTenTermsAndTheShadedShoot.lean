import VerifiedTalmud.Catalog
/-! 81a:1–2, 81a:10. Count six provisions from forest grazing through fishing and five from use behind a fence through burial. The later discussion assigns the permissive paths to Solomon. Count Rav Pappa’s qualification of grazing as a restriction within a single provision. Rabbi Tanḥum and Rabbi Berayes transmit the elder’s explanation. For an otherwise eligible position on the tree, test new growth, absence of fruit and protection from the sun together. -/
namespace Talmud.TheTenTermsAndTheShadedShoot
open Catalog

def paragraph1 : List String := ["שיהו", "מרעין", "בחורשין", "ומלקטין", "עצים", "בשדותיהם", "ומלקטים", "עשבים", "בכל", "מקום", "חוץ", "מתלתן", "וקוטמים", "נטיעות", "בכל", "מקום", "חוץ", "מגרופיות", "של", "זית", "ומעין", "היוצא", "בתחילה", "בני", "העיר", "מסתפקין", "ממנו", "ומחכין", "בימה", "של", "טבריא", "ובלבד", "שלא", "יפרוס", "קלע", "ויעמיד", "את", "הספינה"]
def paragraph2 : List String := ["ונפנין", "לאחורי", "הגדר", "ואפילו", "בשדה", "מליאה", "כרכום", "ומהלכים", "בשבילי", "הרשות", "עד", "שתרד", "רביעה", "שניה", "ומסתלקין", "לצידי", "הדרכים", "מפני", "יתידות", "הדרכים", "והתועה", "בין", "הכרמים", "מפסיג", "ועולה", "מפסיג", "ויורד", "ומת", "מצוה", "קונה", "מקומו:"]
def paragraph10 : List String := ["מן", "חדש", "שאינו", "עושה", "פירות", "ולא", "מן", "ישן", "שהוא", "עושה", "פירות", "ממקום", "שאינו", "רואה", "את", "החמה"]
def context80bp17 : List String := ["ת\"ר", "עשרה", "תנאין", "התנה", "יהושע"]
def context81ap3 : List String := ["שיהו", "מרעין", "בחורשין", "אמר", "רב", "פפא", "לא", "אמרן", "אלא", "דקה", "בגסה", "אבל", "דקה", "בדקה", "וגסה", "בגסה", "לא", "וכל", "שכן", "גסה", "בדקה", "דלא:"]
def context81ap9 : List String := ["וקוטמין", "נטיעה", "בכל", "מקום", "חוץ", "מגרופיות", "של", "זית", "פי'", "ר'", "תנחום", "ור'", "ברייס", "משום", "זקן", "אחד", "בזית", "כביצה", "בקנים", "ובגפנים", "מן", "הפקק", "ולמעלה", "ושאר", "כל", "האילנות", "מן", "אובו", "של", "אילן", "ולא", "מן", "חודו", "של", "אילן"]
def context81bp19 : List String := ["אמרי", "עשרה", "הני", "חד", "סרי", "הויין", "מהלכין", "בשבילי", "הרשות", "שלמה", "אמרה"]
def context81bp1 : List String := ["ולא", "ממקום", "שהוא", "רואה", "את", "החמה", "שנאמר", "(דברים", "לג,", "יד)", "וממגד", "תבואות", "שמש:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph10

inductive Term where
  | forest | wood | herbs | shoots | spring | fishing | privacy | paths | verge | vineyards | burial
  deriving DecidableEq
def provisions : List Term := [.forest, .wood, .herbs, .shoots, .spring, .fishing,
  .privacy, .paths, .verge, .vineyards, .burial]
def attributed := provisions.filter fun x => decide (x ≠ Term.paths)
def grazing (small thick : Bool) := small && thick
def cut (newShoot fruiting exposed : Bool) := newShoot && !fruiting && !exposed

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((context80bp17.drop 1).take 4 = ["עשרה", "תנאין", "התנה", "יהושע"]) else
  if p = «rav-pappa» then decide ((context81ap3.drop 3).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-tanchum» then decide ((context81ap9.drop 9).take 2 = ["ר'", "תנחום"]) else
  if p = «rabbi-berayes» then decide ((context81ap9.drop 11).take 2 = ["ור'", "ברייס"]) else
  false

theorem enumeration (small thick : Bool) :
    (inPassage «joshua» = true ∧
     inPassage «rav-pappa» = true ∧
     (context81bp19.drop 6).take 5 = ["מהלכין", "בשבילי", "הרשות", "שלמה", "אמרה"] ∧
     (words.drop 0).take 3 = ["שיהו", "מרעין", "בחורשין"] ∧
     (words.drop 38).take 3 = ["ונפנין", "לאחורי", "הגדר"] ∧
     (words.drop 45).take 3 = ["ומהלכים", "בשבילי", "הרשות"] ∧
     (words.drop 65).take 4 = ["ומת", "מצוה", "קונה", "מקומו:"]) ∧
    (provisions.length = 11 ∧ attributed.length = 10 ∧ Term.paths ∉ attributed ∧ Term.burial ∈ attributed ∧ (grazing small thick = true ↔ small = true ∧ thick = true)) := by
  refine ⟨by decide, ?_⟩
  cases small <;> cases thick <;> decide

theorem shade (fresh bears sun : Bool) :
    (inPassage «rabbi-tanchum» = true ∧
     inPassage «rabbi-berayes» = true ∧
     (context81bp1.drop 0).take 6 = ["ולא", "ממקום", "שהוא", "רואה", "את", "החמה"] ∧
     (words.drop 69).take 5 = ["מן", "חדש", "שאינו", "עושה", "פירות"] ∧
     (words.drop 80).take 5 = ["ממקום", "שאינו", "רואה", "את", "החמה"]) ∧
    (cut fresh bears sun = true ↔ fresh = true ∧ bears = false ∧ sun = false) := by
  refine ⟨by decide, ?_⟩
  cases fresh <;> cases bears <;> cases sun <;> decide

end Talmud.TheTenTermsAndTheShadedShoot
