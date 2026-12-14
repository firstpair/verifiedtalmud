import VerifiedTalmud.Catalog
/-! 60a:4–5. Toward the public domain, but not toward a partners’ courtyard; the first flag marks the public domain. Entrances that did not face one another; such an opening is allowed anywhere. -/
namespace Talmud.EntrancesNotAligned
open Catalog

def paragraph4 : List String := ["מתני׳", "לא", "יפתח", "אדם", "לחצר", "השותפין", "פתח", "כנגד", "פתח", "וחלון", "כנגד", "חלון", "היה", "קטן", "לא", "יעשנו", "גדול", "אחד", "לא", "יעשנו", "שנים", "אבל", "פותח", "הוא", "לרה\"ר", "פתח", "כנגד", "פתח", "וחלון", "כנגד", "חלון", "היה", "קטן", "עושה", "אותו", "גדול", "ואחד", "עושה", "אותו", "שנים:"]
def paragraph5 : List String := ["גמ׳", "מנהני", "מילי", "א\"ר", "יוחנן", "דאמר", "קרא", "(במדבר", "כד,", "ב)", "וישא", "בלעם", "את", "עיניו", "וירא", "את", "ישראל", "שוכן", "לשבטיו", "מה", "ראה", "ראה", "שאין", "פתחי", "אהליהם", "מכוונין", "זה", "לזה", "אמר", "ראוין", "הללו", "שתשרה", "עליהם", "שכינה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayOpen (towardPublic alignedOpposite : Bool) := towardPublic || !alignedOpposite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 43).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «balaam» then decide ((words.drop 50).take 4 = ["וישא", "בלעם", "את", "עיניו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 21).take 7 = ["אבל", "פותח", "הוא", "לרה\"ר", "פתח", "כנגד", "פתח"]) ∧
    (mayOpen true a = true ∧ mayOpen false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 62).take 6 = ["שאין", "פתחי", "אהליהם", "מכוונין", "זה", "לזה"]) ∧
    (mayOpen p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.EntrancesNotAligned
