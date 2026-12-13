import VerifiedTalmud.Catalog
/-! 1:1:16. The reply to Rabbi Justus of Shunem accepts a limited interval of loss. In a uniform model that loss never exceeds the length of the interval. A permanent exclusion exceeds the temporary one precisely when the comparison extends past that interval. -/
namespace Talmud.MarkerDuration
open Catalog

def words : List String := ["תַּנֵּי", "אֵין", "מְצַיְינִין", "עַל", "הַבָּשָׂר", "שֶׁמָּא", "נִתְאַכֵּל", "הַבָּשָׂר.", "רִבִּי", "יוּסְטָא", "בַּר", "שׁוּנֵם", "בְּעָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "וְלֹא", "נִמְצָא", "מְטַמֵּא", "טַהֲרוֹת", "לְמַפְרֵעַ.", "אָמַר", "לֵיהּ.", "מוטָּב", "שֶׁיִּתְקַלְקְלוּ", "בוֹ", "לְשָׁעָה", "וְאַל", "יִתְקַלְקְלוּ", "בוֹ", "לְעוֹלָם."]

def lost (elapsed temporary : Nat) := min elapsed temporary

def inPassage (p : Person) : Bool :=
  if p = «rebbi-justus-b-shunem» then decide ((words.drop 9).take 3 = ["יוּסְטָא", "בַּר", "שׁוּנֵם"]) else
  false

theorem textualCase (n t : Nat) :
    (inPassage «rebbi-justus-b-shunem» = true ∧
     (words.drop 16).take 5 = ["וְלֹא", "נִמְצָא", "מְטַמֵּא", "טַהֲרוֹת", "לְמַפְרֵעַ."] ∧
     (words.drop 23).take 4 = ["מוטָּב", "שֶׁיִּתְקַלְקְלוּ", "בוֹ", "לְשָׁעָה"]) ∧
    (lost n t ≤ t ∧ lost n t ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold lost
  omega

theorem consequence (n t : Nat) :
    (inPassage «rebbi-justus-b-shunem» = true ∧
     (words.drop 27).take 4 = ["וְאַל", "יִתְקַלְקְלוּ", "בוֹ", "לְעוֹלָם."]) ∧
    (lost n t < n ↔ t < n) := by
  refine ⟨by decide, ?_⟩
  unfold lost
  omega

end Talmud.MarkerDuration
