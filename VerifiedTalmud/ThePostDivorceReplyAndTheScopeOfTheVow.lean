import VerifiedTalmud.Catalog
/-! 11:12:5. Read the terse reply with the preceding vow concerning Jewish men. Other denotes another man covered by that vow and outside denotes the counterexample in the reply. The reported rhetoric is not a generalization about any community. Conditionally model the limited annulment of the opening mishna as personal and temporary. The short reply does not independently establish the duration. -/
namespace Talmud.ThePostDivorceReplyAndTheScopeOfTheVow
open Catalog

def words : List String := ["נִתְגָּרְשָׁה.", "תֵּלֵךְ", "וְתִידְבַּק", "בָּעַרְבִיִּים", "שֶׁחָשְׁקָה", "נַפְשָׁהּ", "בָּהֶם."]

inductive Person1137 where
  | former | other | outside
  deriving DecidableEq
open Person1137
def barred1137 (divorced : Bool) : Person1137 → Bool
  | former => divorced
  | other => true
  | outside => false

theorem textualCase  :
    ((words.drop 0).take 7 = ["נִתְגָּרְשָׁה.", "תֵּלֵךְ", "וְתִידְבַּק", "בָּעַרְבִיִּים", "שֶׁחָשְׁקָה", "נַפְשָׁהּ", "בָּהֶם."]) ∧
    (barred1137 true other = true ∧ barred1137 true outside = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person1137) :
    ((words.drop 0).take 1 = ["נִתְגָּרְשָׁה."]) ∧
    (barred1137 true p ≠ barred1137 false p ↔ p = former) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThePostDivorceReplyAndTheScopeOfTheVow
