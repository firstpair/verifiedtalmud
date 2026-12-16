import VerifiedTalmud.Catalog
/-! 2:3:2. Limit acceptance to testimony sufficient here to rely on purity. A statement that the fruit never became susceptible is accepted. An assertion of impurity is not a claim of purity. Distinguish the claimed outcome from the evidence accepted for it. Only the claim of purity following preparation separates the two tests. -/
namespace Talmud.TrustAboutPreparationOfProduce
open Catalog

def words : List String := ["הלכה:", "אֵינוֹ", "לוֹקֵחַ", "הִימֶּינּוּ", "לַח.", "הָא", "יָבֵשׁ", "מוּתָּר", "שֶׁעַמֵּי", "הָאָרֶץ", "נֶאֱמָנִין", "עַל", "הֶכְשֵׁירוּת.", "וְתַנִּי", "כֵן", "נֶאֱמָן", "עַם", "הָאָרֶץ", "לוֹמַר", "הַפֵּירוֹת", "הַלָּלוּ", "לֹא", "הוּכְשְׁרוּ.", "אֲבָל", "אֵינוֹ", "נֶאֱמָן", "לוֹמַר", "הוּכְשְׁרוּ", "אֶלָּא", "שֶׁלֹּא", "קִיבְּלוּ", "אֶת", "הַטּוּמְאָה."]

inductive Claim1039 where
  | neverPrepared | preparedButPure | preparedAndImpure
  deriving DecidableEq
open Claim1039
def pure1039 : Claim1039 → Bool
  | preparedAndImpure => false
  | _ => true
def accepted1039 : Claim1039 → Bool
  | neverPrepared => true
  | _ => false

theorem textualCase (c : Claim1039) :
    ((words.drop 15).take 8 = ["נֶאֱמָן", "עַם", "הָאָרֶץ", "לוֹמַר", "הַפֵּירוֹת", "הַלָּלוּ", "לֹא", "הוּכְשְׁרוּ."]) ∧
    (accepted1039 c = true → pure1039 c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Claim1039) :
    ((words.drop 23).take 10 = ["אֲבָל", "אֵינוֹ", "נֶאֱמָן", "לוֹמַר", "הוּכְשְׁרוּ", "אֶלָּא", "שֶׁלֹּא", "קִיבְּלוּ", "אֶת", "הַטּוּמְאָה."]) ∧
    (pure1039 c = true ∧ accepted1039 c = false ↔ c = preparedButPure) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TrustAboutPreparationOfProduce
