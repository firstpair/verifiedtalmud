import VerifiedTalmud.Catalog
/-! 138a:6. For Rabbi Meir, the Sages and Rabbi Eliezer in order, the pair records permission beforehand and liability afterward. Both prohibitive views agree on the first question and disagree on the second. Each possible pair of answers occurs except permission together with liability. Exemption alone therefore cannot distinguish the Sages from the permissive opinion. -/
namespace Talmud.GoldenCityThreeRulings
open Catalog

def words : List String := ["מאי", "היא", "דתניא", "לא", "תצא", "אשה", "בעיר", "של", "זהב", "ואם", "יצאה", "חייבת", "חטאת", "דברי", "ר\"מ", "וחכמים", "אומרים", "לא", "תצא", "ואם", "יצאה", "פטורה", "ר\"א", "אומר", "יוצאה", "אשה", "בעיר", "של", "זהב", "לכתחילה"]

def positions : List (Bool × Bool) := [(false,true), (false,false), (true,false)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 1 = ["ר\"מ"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 22).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 4 = ["ואם", "יצאה", "חייבת", "חטאת"] ∧
     (words.drop 17).take 5 = ["לא", "תצא", "ואם", "יצאה", "פטורה"] ∧
     (words.drop 24).take 6 = ["יוצאה", "אשה", "בעיר", "של", "זהב", "לכתחילה"]) ∧
    (positions.map Prod.fst = [false,false,true] ∧ positions.map Prod.snd = [true,false,false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 5 = ["לא", "תצא", "ואם", "יצאה", "פטורה"] ∧
     (words.drop 24).take 6 = ["יוצאה", "אשה", "בעיר", "של", "זהב", "לכתחילה"]) ∧
    ((p,l) ∈ positions ↔ ¬ (p = true ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

end Talmud.GoldenCityThreeRulings
