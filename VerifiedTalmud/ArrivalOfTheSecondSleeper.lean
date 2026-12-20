import VerifiedTalmud.Catalog
/-! 2:8:1. Use the full loss in both the accidental and deliberate cases. Exclude a later arrival for this comparison. The stated measure is the same for injury to the eye and for damage to utensils. Fix two sleepers and let the flag mark that the other came later. With no priority both fall under the general rule. With successive arrival, only the newcomer bears the stated responsibility. -/
namespace Talmud.ArrivalOfTheSecondSleeper
open Catalog

def words : List String := ["משנה:", "אָדָם", "מוּעָד", "לְעוֹלָם", "בֵּין", "שׁוֹגֵג", "בֵּין", "מֵזִיד", "בֵּין", "עֵר", "בֵּין", "יָשֵׁן.", "סִימָּא", "אֶת", "עֵין", "חֲבֵירוֹ", "וְשִׁבַּר", "אֶת", "הַכֵּלִים", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם."]
def context2s8p2 : List String := ["הלכה:", "אָדָם", "מוּעָד", "לְעוֹלָם", "כול׳.", "אָמַר", "רִבִּי", "יִצְחָק.", "מַתְנִיתָא", "בְּשֶׁהָיוּ", "שְׁנֵיהֶם", "יְשֵׁינִין.", "אֲבָל", "אִם", "הָיָה", "אֶחָד", "מֵהֶן", "יָשֵׁן", "וּבָא", "חֲבֵירוֹ", "לִישָׁן", "אֶצְלוֹ", "זֶה", "שֶׁבָּא", "לִישָׁן", "אֶצְלוֹ", "הוּא", "הַמּוּעָד."]


def bears (asleep laterNeighbor : Bool) := !(asleep && laterNeighbor)
def restitution (asleep laterNeighbor : Bool) (amount : Nat) :=
  if bears asleep laterNeighbor then amount else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((context2s8p2.drop 5).take 3 = ["אָמַר", "רִבִּי", "יִצְחָק."]) else
  false

theorem ordinaryCase (a : Bool) (n : Nat) :
    ((words.drop 4).take 8 = ["בֵּין", "שׁוֹגֵג", "בֵּין", "מֵזִיד", "בֵּין", "עֵר", "בֵּין", "יָשֵׁן."] ∧
     (words.drop 19).take 3 = ["מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם."]) ∧
    (restitution a false n = n ∧ restitution a false n = restitution (!a) false n) := by
  refine ⟨by decide, ?_⟩
  cases a <;> simp [restitution, bears]

theorem sequenceOfArrival (later : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (context2s8p2.drop 22).take 6 = ["זֶה", "שֶׁבָּא", "לִישָׁן", "אֶצְלוֹ", "הוּא", "הַמּוּעָד."] ∧
     (words.drop 1).take 11 = ["אָדָם", "מוּעָד", "לְעוֹלָם", "בֵּין", "שׁוֹגֵג", "בֵּין", "מֵזִיד", "בֵּין", "עֵר", "בֵּין", "יָשֵׁן."]) ∧
    ((bears true later = false ∧ bears true false = true) ↔ later = true) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

end Talmud.ArrivalOfTheSecondSleeper
