import VerifiedTalmud.Catalog
/-! 57a:19. Restrict attention to the two shared exclusions and the unusual birth disputed in the reports from Rabbi Yehoshua by Rabbi Elazar of Bartota and Rabbi Akiva. Hold the analogy fixed and vary the birth classification. The continuation adopts Rabbi Shimon’s full-birth classification here, declining Rabbi Yoḥanan’s limitation on its use for animals. Assume no other disqualification. -/
namespace Talmud.TheAnalogyAndTheExceptionalBirth
open Catalog

def words : List String := ["לעולם", "גמר", "וביוצא", "דופן"]

def context57ap17 : List String := ["ת\"ר", "הכל", "נכנסין", "לדיר", "להתעשר", "חוץ", "מן", "הכלאים", "והטרפה", "דברי", "ר\"א", "בר'", "יהודה", "איש", "כפר", "ברתותא", "שאמר", "משום", "ר'", "יהושע", "אמר", "ר\"ע", "אני", "שמעתי", "הימנו", "אף", "יוצא", "דופן", "ומחוסר", "זמן", "ויתום"]
def context57bp1 : List String := ["סבר", "לה", "כר\"ש", "דאמר", "יוצא", "דופן", "ולד", "מעליא", "הוא", "ודלא", "כר'", "יוחנן"]
def context57ap18 : List String := ["ות\"ק", "אי", "גמר", "תחת", "תחת", "מקדשים", "הני", "נמי", "לא", "ואי", "לא", "גמר", "בשלמא", "טרפה", "(ויקרא", "כז,", "לב)", "כל", "אשר", "יעבור", "תחת", "השבט", "כתיב", "פרט", "לטרפה", "שאינה", "עוברת", "אלא", "כלאים", "מנא", "ליה"]
inductive CaseType where
  | mixed | torn | surgical
  deriving DecidableEq
def excluded (fullBirth : Bool) : CaseType → Bool
  | .mixed | .torn => true
  | .surgical => !fullBirth
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yehudah-of-bartota» then decide ((context57ap17.drop 10).take 6 = ["ר\"א", "בר'", "יהודה", "איש", "כפר", "ברתותא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context57ap17.drop 17).take 3 = ["משום", "ר'", "יהושע"]) else
  if p = «rabbi-akiva» then decide ((context57ap17.drop 20).take 2 = ["אמר", "ר\"ע"]) else
  if p = «shimon-bar-yochai» then decide ((context57bp1.drop 2).take 7 = ["כר\"ש", "דאמר", "יוצא", "דופן", "ולד", "מעליא", "הוא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context57bp1.drop 9).take 3 = ["ודלא", "כר'", "יוחנן"]) else
  false

theorem textualCase (x : CaseType) :
    (inPassage «rabbi-elazar-b-yehudah-of-bartota» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 2 = ["לעולם", "גמר"]) ∧
    (((context57ap17.drop 5).take 4 = ["חוץ", "מן", "הכלאים", "והטרפה"] ∧ (context57ap17.drop 25).take 6 = ["אף", "יוצא", "דופן", "ומחוסר", "זמן", "ויתום"] ∧ (context57ap18.drop 1).take 5 = ["אי", "גמר", "תחת", "תחת", "מקדשים"]) ∧ (excluded false x = excluded true x ↔ x = .mixed ∨ x = .torn)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (full : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 2 = ["וביוצא", "דופן"]) ∧
    (((context57ap18.drop 1).take 5 = ["אי", "גמר", "תחת", "תחת", "מקדשים"]) ∧ (excluded full .surgical = false ↔ full = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases full <;> decide

end Talmud.TheAnalogyAndTheExceptionalBirth
