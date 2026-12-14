import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4:1:11. The flags mark the oil still standing at the parapet and its being worth less there. If both hold, this is the time to redeem it. Rebbi Mana is not linked: the catalog has two entries for him. There it is not worth six minas, so redemption money is less; once the oil is gone, the chance passes. -/
namespace Talmud.OilAtTheParapetOfAcco
open Catalog

def words : List String := ["רִבִּי", "מָנָא", "הֲוָה", "לֵיהּ", "מְשָׁח", "וְאַחְתֵּיהּ", "לְעַכּוֹ.", "אָמַר", "לֵיהּ", "רִבִּי", "חִיָיה", "בַּר", "אָדָא", "אִין", "הַהוּא", "מִישְׁחָךְ", "דְּבֵית", "מַעֲקֶה", "קַיָים", "הָא", "עֹנָתָךְ", "דְּנִיפְרְקִינֵיהּ", "דְּלָא", "טָב", "שִׁיתָא", "מָנֵי."]

abbrev redeemThere (oilStillThere worthLessThere : Bool) : Bool := oilStillThere && worthLessThere

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hiyya-b-ada» then decide ((words.drop 7).take 6 = ["אָמַר", "לֵיהּ", "רִבִּי", "חִיָיה", "בַּר", "אָדָא"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rebbi-hiyya-b-ada» = true ∧
     (words.drop 13).take 6 = ["אִין", "הַהוּא", "מִישְׁחָךְ", "דְּבֵית", "מַעֲקֶה", "קַיָים"]) ∧
    (redeemThere s w = true ↔ s = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rebbi-hiyya-b-ada» = true ∧
     (words.drop 19).take 7 = ["הָא", "עֹנָתָךְ", "דְּנִיפְרְקִינֵיהּ", "דְּלָא", "טָב", "שִׁיתָא", "מָנֵי."]) ∧
    (redeemThere false w = false ∧ redeemThere true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OilAtTheParapetOfAcco
