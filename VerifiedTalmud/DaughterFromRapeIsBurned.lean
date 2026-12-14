import VerifiedTalmud.Catalog
/-! 9:1:8. The first flag marks a priest’s daughter who committed adultery, the second a man who copulates with his daughter born of a rape. Ḥizqiah is taken as Ḥizkiyah son of Rabbi Ḥiyya, the amora who teaches baraitot; this identification is assumed. Ḥizqiah reads “man” as including a man who copulates with his daughter born of a rape, who is burned. -/
namespace Talmud.DaughterFromRapeIsBurned
open Catalog

def words : List String := ["מְנָא", "לֵיהּ.", "אַשְׁכַּח", "תַּנֵּי", "חִזְקִיָּה.", "וּבַת", "אִישׁ", "כֹּהֵן", "כִּי", "תֵחֵל", "לִזְנוֹת.", "מַה", "תַלְמוּד", "לוֹמַר", "אִישׁ.", "אֶלָּא", "לָהָבִיא", "הַבָּא", "עַל", "בִּתּוֹ", "מִן", "הָאוֹנְסִין", "שֶׁהוּא", "בִשְׂרֵיפָה."]

abbrev burned (cohenDaughter ownDaughterRape : Bool) : Bool := cohenDaughter || ownDaughterRape

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 3).take 2 = ["תַּנֵּי", "חִזְקִיָּה."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 5).take 5 = ["וּבַת", "אִישׁ", "כֹּהֵן", "כִּי", "תֵחֵל"]) ∧
    (burned c false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 16).take 6 = ["לָהָבִיא", "הַבָּא", "עַל", "בִּתּוֹ", "מִן", "הָאוֹנְסִין"]) ∧
    (burned false true = true ∧ burned false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaughterFromRapeIsBurned
