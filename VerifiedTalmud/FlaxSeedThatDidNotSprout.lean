import VerifiedTalmud.Catalog
/-! 93a:10–12. The first flag says the seed is used only for planting, the second that most buyers buy it for planting. Even flax seed, mostly bought for planting, does not make him liable: the majority is not followed. Garden seeds that are not eaten serve only for planting, so the seller is liable for them whatever the majority. Rabbi Yosei (ben Ḥalafta) then disagrees about flax; his words fall in the next paragraph and are not modeled. -/
namespace Talmud.FlaxSeedThatDidNotSprout
open Catalog

def paragraph10 : List String := ["ת\"ש", "המוכר", "פירות", "לחברו", "וזרען", "ולא", "צמחו", "ואפי'", "זרע", "פשתן", "אינו", "חייב", "באחריותן"]
def paragraph11 : List String := ["מאי", "אפי'", "לאו", "אפילו", "זרע", "פשתן", "דרובא", "לזריעה", "זבני", "ואפ\"ה", "לא", "אזלינן", "בתר", "רובא"]
def paragraph12 : List String := ["תנאי", "היא", "דתניא", "המוכר", "פירות", "לחברו", "וזרען", "ולא", "צמחו", "זרעוני", "גינה", "שאין", "נאכלין", "חייב", "באחריותן", "זרע", "פשתן", "אינו", "חייב", "באחריותן", "רבי", "יוסי", "אומר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev sellerLiable (onlyForPlanting majorityForPlanting : Bool) : Bool := onlyForPlanting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 47).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 6 = ["ואפי'", "זרע", "פשתן", "אינו", "חייב", "באחריותן"]) ∧
    (sellerLiable false true = false ∧ sellerLiable false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 36).take 6 = ["זרעוני", "גינה", "שאין", "נאכלין", "חייב", "באחריותן"]) ∧
    (sellerLiable true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FlaxSeedThatDidNotSprout
