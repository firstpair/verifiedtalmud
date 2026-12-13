import VerifiedTalmud.Catalog
/-! 8:8:2. Rabbi Yose son of Rabbi Avun distinguishes a loss between slaughter and sprinkling from one after atonement. Taking sprinkling as completion, the later case cannot belong to that interval. Given a loss strictly after slaughter and away from the instant of sprinkling, it lies either in the stated interval or after completion. The exact boundary is left open. -/
namespace Talmud.BereavementAndAcceptance
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "מַתְנִיתָא", "בְּשֶׁנַּעֲשֶׂה", "אוֹנֵן", "מִשָּׂעָה", "רִאשׁוֹנְה", "בֵין", "שְׁחִיטָה", "לִזְרִיקָה.", "אֲבָל", "אִם", "נַעֲשֶׂה", "אוֹנֵן", "לְאַחַר", "כַּפָּרָה", "כְּבָר", "הוּרְצָה."]

def during (slaughter loss sprinkling : Nat) := slaughter < loss ∧ loss < sprinkling

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 2).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (s t e : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 6).take 8 = ["מַתְנִיתָא", "בְּשֶׁנַּעֲשֶׂה", "אוֹנֵן", "מִשָּׂעָה", "רִאשׁוֹנְה", "בֵין", "שְׁחִיטָה", "לִזְרִיקָה."] ∧
     (words.drop 14).take 8 = ["אֲבָל", "אִם", "נַעֲשֶׂה", "אוֹנֵן", "לְאַחַר", "כַּפָּרָה", "כְּבָר", "הוּרְצָה."]) ∧
    (during s t e → ¬ e < t) := by
  refine ⟨by decide, ?_⟩
  unfold during
  omega

theorem consequence (s t e : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 11).take 3 = ["בֵין", "שְׁחִיטָה", "לִזְרִיקָה."] ∧
     (words.drop 18).take 4 = ["לְאַחַר", "כַּפָּרָה", "כְּבָר", "הוּרְצָה."]) ∧
    (s < t → t ≠ e → during s t e ∨ e < t) := by
  refine ⟨by decide, ?_⟩
  unfold during
  omega

end Talmud.BereavementAndAcceptance
