import VerifiedTalmud.Catalog
/-! 3:1:6. Rabbi Yoḥanan places the owners’ act before the conclusion of judgment. At fixed time of slaughter, postponing the verdict can move the case into his explanation exactly when the old verdict was no later than the act and the new one is later. On this chronology any act of carrying out the judgment at or after its conclusion must be strictly later than the owners’ act. The example thus separates the food restriction from the assumption of a completed sentence. -/
namespace Talmud.YohananAndTheEarlierSlaughter
open Catalog

def words : List String := ["בְּמַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן.", "מְמַשְׁמַע", "שֶׁנֶּאֱמַר", "סָקוֹל", "יִסָּקֵל", "הַשּׁוֹר", "וְכִי", "אֵין", "אָנוּ", "יוֹדְעִין", "שֶׁבְּשָׂרוֹ", "אָסוּר", "בַּאֲכִילָה.", "וּמַה", "תַלְמוּד", "לוֹמַר", "לֹא", "יֵאָכֵל", "אֶת", "בְּשָׂרוֹ.", "לְהוֹדִיעֲךָ", "שֶׁכְּשֵׁם", "שֶׁאָסוּר", "בַּאֲכִילָה", "כָּךְ", "הוּא", "אָסוּר", "בַּהֲנָיָיה.", "מַה", "עָבַד", "לָהּ", "רִבִּי", "יוֹחָנָן.", "פָּתַר", "לָהּ", "בְּשֶׁקָּדְמוּ", "הַבְּעָלִים", "וּשְׁחָטוּהוּ", "עַד", "שֶׁלֹּא", "נִגְמַר", "דִּינוֹ."]

def prior (act verdict : Nat) := act < verdict

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (t a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 3 = ["סָקוֹל", "יִסָּקֵל", "הַשּׁוֹר"] ∧
     (words.drop 39).take 7 = ["בְּשֶׁקָּדְמוּ", "הַבְּעָלִים", "וּשְׁחָטוּהוּ", "עַד", "שֶׁלֹּא", "נִגְמַר", "דִּינוֹ."]) ∧
    ((¬ prior t a ∧ prior t b) ↔ a ≤ t ∧ t < b) := by
  refine ⟨by decide, ?_⟩
  unfold prior
  omega

theorem consequence (t v x : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 4 = ["לֹא", "יֵאָכֵל", "אֶת", "בְּשָׂרוֹ."] ∧
     (words.drop 42).take 4 = ["עַד", "שֶׁלֹּא", "נִגְמַר", "דִּינוֹ."]) ∧
    (prior t v → v ≤ x → t < x ∧ x ≠ t) := by
  refine ⟨by decide, ?_⟩
  unfold prior
  omega

end Talmud.YohananAndTheEarlierSlaughter
