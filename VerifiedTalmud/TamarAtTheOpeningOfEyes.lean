import VerifiedTalmud.Catalog
/-! 10a:19–20. The number names the reading of “the opening of Einayim”: 1 for Abraham’s doorway, which all eyes looked to see (Rabbi Alexandri), 2 for a place called Einayim (Rabbi Ḥanin in Rabbi’s name). Rabbi Ḥanin is left unnamed, since the catalog’s rebbi-hanin is spelled רב חנין. She gave “eyes” to her words: asked if she was a gentile, married, betrothed by her father or impure, she answered that she was a convert, unmarried, an orphan and pure — four answers. -/
namespace Talmud.TamarAtTheOpeningOfEyes
open Catalog

def paragraph19 : List String := ["(בראשית", "לח,", "יד)", "ותשב", "בפתח", "עינים", "א\"ר", "אלכסנדרי", "מלמד", "שהלכה", "וישבה", "לה", "בפתחו", "של", "אברהם", "אבינו", "מקום", "שכל", "עינים", "צופות", "לראותו", "ר'", "חנין", "א\"ר", "מקום", "הוא", "ששמו", "עינים", "וכן", "הוא", "אומר", "(יהושע", "טו,", "לד)", "תפוח", "והעינם"]
def paragraph20 : List String := ["ר'", "שמואל", "בר", "נחמני", "אמר", "שנתנה", "עינים", "לדבריה", "כשתבעה", "אמר", "לה", "שמא", "נכרית", "את", "אמרה", "ליה", "גיורת", "אני", "שמא", "אשת", "איש", "את", "אמרה", "ליה", "פנויה", "אני", "שמא", "קיבל", "בך", "אביך", "קידושין", "אמרה", "ליה", "יתומה", "אני", "שמא", "טמאה", "את", "אמרה", "ליה", "טהורה", "אני"]

def words : List String := paragraph19 ++ paragraph20
abbrev einayim (alexandriView haninView : Bool) : Nat := if alexandriView then 1 else if haninView then 2 else 0
abbrev answers : List String := ["convert", "unmarried", "orphan", "pure"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-alexandri» then decide ((words.drop 7).take 1 = ["אלכסנדרי"]) else
  if p = «abraham» then decide ((words.drop 14).take 2 = ["אברהם", "אבינו"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 37).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-alexandri» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 8).take 8 = ["מלמד", "שהלכה", "וישבה", "לה", "בפתחו", "של", "אברהם", "אבינו"]) ∧
    (einayim true false = 1 ∧ einayim false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-alexandri» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 52).take 2 = ["גיורת", "אני"]) ∧
    (answers.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TamarAtTheOpeningOfEyes
