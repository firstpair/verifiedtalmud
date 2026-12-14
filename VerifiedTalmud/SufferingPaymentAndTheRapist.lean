import VerifiedTalmud.Catalog
/-! 4:1:3. A seducer pays for shame, diminution and the fine: three. The anonymous mishna adds suffering for the rape victim: four. Rebbi Simeon frees the rapist from paying for suffering, leaving three. The Tanna Rabbi Shimon bar Yoḥai is meant. -/
namespace Talmud.SufferingPaymentAndTheRapist
open Catalog

def words : List String := ["וְהַצַּעַר", "בִּתְפוּסָה.", "בָּאֲנוּסָה.", "וּדְלֹא", "כְרִבִּי", "שִׁמְעוֹן.", "דְּרִבִּי", "שִׁמְעוֹן", "פּוֹטֵר", "אֶת", "הָאוֹנֵס", "מִן", "הַצַּעַר."]

abbrev payments (rape simeon : Bool) : Nat := 3 + (if rape && !simeon then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 3 = ["דְּרִבִּי", "שִׁמְעוֹן", "פּוֹטֵר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 3 = ["וּדְלֹא", "כְרִבִּי", "שִׁמְעוֹן."]) ∧
    (payments true false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 7 = ["דְּרִבִּי", "שִׁמְעוֹן", "פּוֹטֵר", "אֶת", "הָאוֹנֵס", "מִן", "הַצַּעַר."]) ∧
    (payments true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SufferingPaymentAndTheRapist
