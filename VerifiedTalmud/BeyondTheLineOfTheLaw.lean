import VerifiedTalmud.Catalog
/-! 100a:1. The first flag marks acts of kindness such as visiting the sick, the second acting beyond the letter of the law. The verse asks for both, so given conduct beyond the letter, what is expected follows the acts of kindness. The flags are as before. “That they shall do” is acting beyond the letter of the law, so even with acts of kindness what is expected depends on it. -/
namespace Talmud.BeyondTheLineOfTheLaw
open Catalog

def words : List String := ["בית", "חייהם", "את", "הדרך", "זו", "גמילות", "חסדים", "ילכו", "זו", "ביקור", "חולים", "בה", "זו", "קבורה", "את", "המעשה", "זה", "הדין", "אשר", "יעשון", "זו", "לפנים", "משורת", "הדין"]

abbrev expected (kindness beyondLetter : Bool) : Bool := kindness && beyondLetter

theorem textualCase (k : Bool) :
    ((words.drop 2).take 9 = ["את", "הדרך", "זו", "גמילות", "חסדים", "ילכו", "זו", "ביקור", "חולים"]) ∧
    (expected k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (b : Bool) :
    ((words.drop 18).take 6 = ["אשר", "יעשון", "זו", "לפנים", "משורת", "הדין"]) ∧
    (expected true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BeyondTheLineOfTheLaw
