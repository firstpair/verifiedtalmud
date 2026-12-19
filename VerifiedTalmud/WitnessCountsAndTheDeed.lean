import VerifiedTalmud.Catalog
/-! 160a:3–4. Assume other conditions met. One signature is insufficient for either type, two suffice only for an ordinary deed, and from three onward both pass. Rabbi Ḥanina reads the written and sealed forms as ordinary and tied. On the continuation the respective witness words give two and three. Count the second as one additional witness. -/
namespace Talmud.WitnessCountsAndTheDeed
open Catalog

def paragraph3 : List String := ["גט", "פשוט", "עדיו", "בשנים", "ומקושר", "בשלשה", "פשוט", "שכתב", "בו", "עד", "אחד", "ומקושר", "שכתב", "בו", "שני", "עדים", "שניהם", "פסולין:"]
def paragraph4 : List String := ["גמ׳", "מנהני", "מילי", "אמר", "ר'", "חנינא", "דאמר", "קרא", "(ירמיהו", "לב,", "מד)", "שדות", "בכסף", "יקנו", "וכתוב", "בספר", "וחתום", "והעד", "עדים", "שדות", "בכסף", "יקנו", "וכתוב", "בספר"]

def words : List String := paragraph3 ++ paragraph4
def context160ap4 : List String := ["גמ׳", "מנהני", "מילי", "אמר", "ר'", "חנינא", "דאמר", "קרא", "(ירמיהו", "לב,", "מד)", "שדות", "בכסף", "יקנו", "וכתוב", "בספר", "וחתום", "והעד", "עדים", "שדות", "בכסף", "יקנו", "וכתוב", "בספר"]
def context160bp1 : List String := ["זה", "פשוט", "וחתום", "זה", "מקושר", "והעד", "שנים", "עדים", "שלשה", "הא", "כיצד", "שנים", "לפשוט", "שלשה", "למקושר"]
def minimum (tied : Bool) := if tied then 3 else 2
abbrev valid (tied : Bool) (n : Nat) := minimum tied ≤ n
def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((context160ap4.drop 4).take 2 = ["ר'", "חנינא"]) else
  false

theorem textualCase (n : Nat) :
    ((words.drop 0).take 6 = ["גט", "פשוט", "עדיו", "בשנים", "ומקושר", "בשלשה"] ∧
     (words.drop 16).take 2 = ["שניהם", "פסולין:"]) ∧
    ((valid false n ∧ ¬ valid true n) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  simp [valid, minimum]; omega

theorem consequence (t : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 32).take 5 = ["וכתוב", "בספר", "וחתום", "והעד", "עדים"]) ∧
    (((context160bp1.drop 0).take 9 = ["זה", "פשוט", "וחתום", "זה", "מקושר", "והעד", "שנים", "עדים", "שלשה"]) ∧ (minimum t = 2 + t.toNat ∧ ¬ valid t (1 + t.toNat))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WitnessCountsAndTheDeed
