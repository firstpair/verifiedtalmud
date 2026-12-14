import VerifiedTalmud.Catalog
/-! 1:1:7. Read the repeated violation formula in Rabbi Jacob bar Aḥa’s report from Rabbi Zeira as two alternative grounds. Compare a hypothetical cumulative requirement. Keep the second transaction fixed. The consequence is the presence of a penalty, without a claim about its amount. -/
namespace Talmud.ZeiraTwoPledges
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "זְעִירָא", "מִן", "מַה", "דְתַנֵּי", "אֵין", "מֲמַשְׁכְּנִין", "אוֹתוֹ", "וְלֹא", "מַרְהִינִין", "אוֹתוֹ", "הָדָא", "אָמְרָה", "עָבַר", "וּמִישְׁכֵּן", "עָבַר", "וְהִרְהֵין", "קוֹנְסִין", "בּוֹ."]

abbrev penalty (first second : Bool) := first || second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 1).take 1 = ["יַעֲקֹב"]) else
  if p = «rav-zera» then decide ((words.drop 6).take 1 = ["זְעִירָא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 10).take 6 = ["אֵין", "מֲמַשְׁכְּנִין", "אוֹתוֹ", "וְלֹא", "מַרְהִינִין", "אוֹתוֹ"] ∧
     (words.drop 18).take 6 = ["עָבַר", "וּמִישְׁכֵּן", "עָבַר", "וְהִרְהֵין", "קוֹנְסִין", "בּוֹ."]) ∧
    (penalty a b ≠ (a && b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 16).take 8 = ["הָדָא", "אָמְרָה", "עָבַר", "וּמִישְׁכֵּן", "עָבַר", "וְהִרְהֵין", "קוֹנְסִין", "בּוֹ."]) ∧
    (penalty a b ≠ penalty false b ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ZeiraTwoPledges
