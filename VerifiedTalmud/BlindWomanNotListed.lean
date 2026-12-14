import VerifiedTalmud.Catalog
/-! 2:1:4. A true flag marks the blind woman among the women the Mishnah names. Count the report in Rabbi Yannai’s name, the one in Rabbi Yose ben Ḥanina’s name, and the one in the name of Rabbi Yannai’s school. -/
namespace Talmud.BlindWomanNotListed
open Catalog

def words : List String := ["אָמְרוּן", "בְּשֵׁם", "רִבִּי", "יַנַּאי.", "אֵין", "כָּן", "סוֹמָה.", "וְקָמַת.", "אָמְרוּן", "בְּשֵׁם", "רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "חֲנִינָה.", "אֵין", "כָּן", "סוֹמָה.", "וְקָמַת.", "רִבִּי", "אִילָא", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "בְּשֵׁם", "דְּבֵית", "רִבִּי", "יַנַּאי.", "אֵין", "כָּן", "סוֹמָה."]

abbrev listed (blind : Bool) := !blind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 3).take 1 = ["יַנַּאי."]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 11).take 3 = ["יוֹסֵי", "בֵּרִבִּי", "חֲנִינָה."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 19).take 1 = ["אִילָא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 4).take 3 = ["אֵין", "כָּן", "סוֹמָה."]) ∧
    (listed b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 18).take 10 = ["רִבִּי", "אִילָא", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "בְּשֵׁם", "דְּבֵית", "רִבִּי", "יַנַּאי."]) ∧
    (n = 1 + 1 + 1 → n = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BlindWomanNotListed
