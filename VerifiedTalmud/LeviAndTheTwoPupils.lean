import VerifiedTalmud.Catalog
/-! 3:8:3. Track departure of the troops separately from the pupil’s hand withering. Record only what is narrated in each case, without inferring the cause of either event. The last attempt expressly lacks both effects. Lack of a reported hand injury alone therefore does not determine whether the troops leave. -/
namespace Talmud.LeviAndTheTwoPupils
open Catalog

def words : List String := ["לֵוִי", "בֶּן", "סִיסִי", "בָאוּ", "הַגַּיְיסוֹת", "לְעִירוֹ.", "נָטַל", "סֵפְר", "תּוֹרָה", "וְעָלָה", "לְרֹאשׁ", "הַגַּג.", "אָמַר.", "רִבּוֹן", "הָעוֹלָמִים.", "אִין", "בָּטְלִית", "חָדָא", "מִילָּה", "מִן", "הָדֵין", "סֵפֶר", "אוֹרַיְתָא", "יַיעֲלוּן", "לוֹן.", "וְאִין", "לָא", "יִיזְלוּן", "לוֹן.", "מִיַּד", "אִיתְבְּעוּן", "וְלָא", "אִשְׁתַּכְּחוּן.", "תַּלְמִידֵיהּ", "עֲבַד", "כֵּן.", "יָבְשָׁת", "יָדֵיהּ", "וְאָזְלוּן", "לוֹן.", "תַּלְמִיד", "תַּלְמִידֵיהּ", "עֲבַד", "כֵּן.", "לָא", "יָבְשָׁת", "יָדֵיהּ", "וְלָא", "אָזְלוּן", "לוֹן.", "לוֹמַר", "שֶׁאֵין", "שׁוֹטֶה", "נִפְגַּע", "וְלֹא", "בְשַׂר", "הַמֵּת", "מַרְגִּישׁ", "בָּאוּזְמֵל."]

inductive Attempt where
  | levi | pupil | nextPupil
  deriving DecidableEq
def withdrew (a : Attempt) := a != .nextPupil
def handWithered (a : Attempt) := a == .pupil

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 3 = ["לֵוִי", "בֶּן", "סִיסִי"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 3).take 3 = ["בָאוּ", "הַגַּיְיסוֹת", "לְעִירוֹ."] ∧
     (words.drop 6).take 6 = ["נָטַל", "סֵפְר", "תּוֹרָה", "וְעָלָה", "לְרֹאשׁ", "הַגַּג."] ∧
     (words.drop 29).take 4 = ["מִיַּד", "אִיתְבְּעוּן", "וְלָא", "אִשְׁתַּכְּחוּן."] ∧
     (words.drop 33).take 7 = ["תַּלְמִידֵיהּ", "עֲבַד", "כֵּן.", "יָבְשָׁת", "יָדֵיהּ", "וְאָזְלוּן", "לוֹן."]) ∧
    (withdrew .levi = true ∧ withdrew .pupil = true ∧ handWithered .levi ≠ handWithered .pupil) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 40).take 10 = ["תַּלְמִיד", "תַּלְמִידֵיהּ", "עֲבַד", "כֵּן.", "לָא", "יָבְשָׁת", "יָדֵיהּ", "וְלָא", "אָזְלוּן", "לוֹן."]) ∧
    (handWithered .levi = handWithered .nextPupil ∧ withdrew .levi ≠ withdrew .nextPupil) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviAndTheTwoPupils
