import VerifiedTalmud.Catalog
/-! 15b:9–10. The first flag says the view is Rabbi Eliezer’s, the second that the animal is an ox. The ox is tried by twenty-three; any other beast may be killed by whoever is first, who merits in Heaven’s eyes, as Reish Lakish read it. Zero marks no court at all. A snake: for Rabbi Akiva even a snake that killed is tried by twenty-three, while the first tanna has it killed without a court. -/
namespace Talmud.WhoKillsADangerousBeastFirst
open Catalog

def paragraph9 : List String := ["מאי", "זכה", "זכה", "לשמים", "תניא", "כוותיה", "דר\"ל", "אחד", "שור", "שהמית", "ואחד", "בהמה", "וחיה", "שהמיתו", "בכ\"ג", "ר'", "אליעזר", "אומר", "שור", "שהמית", "בעשרים", "ושלשה", "ושאר", "בהמה", "וחיה", "שהמיתו", "כל", "הקודם", "להורגן", "זכה", "בהן", "לשמים:"]
def paragraph10 : List String := ["ר\"ע", "אומר", "כו':", "ר\"ע", "היינו", "ת\"ק", "איכא", "בינייהו", "נחש:"]

def words : List String := paragraph9 ++ paragraph10
abbrev judges (eliezerView isOx : Bool) : Nat := if eliezerView && !isOx then 0 else 23
abbrev needsCourt (akivaView isSnake : Bool) : Bool := akivaView || !isSnake

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 3 = ["תניא", "כוותיה", "דר\"ל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 4 = ["ר'", "אליעזר", "אומר", "שור"]) else
  if p = «rabbi-akiva» then decide ((words.drop 35).take 2 = ["ר\"ע", "היינו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 26).take 5 = ["כל", "הקודם", "להורגן", "זכה", "בהן"]) ∧
    (judges true false = 0 ∧ judges true true = 23 ∧ judges false a = 23) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 35).take 5 = ["ר\"ע", "היינו", "ת\"ק", "איכא", "בינייהו"]) ∧
    (needsCourt true true = true ∧ needsCourt false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WhoKillsADangerousBeastFirst
