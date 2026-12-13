import VerifiedTalmud.Catalog
/-! 6:6:3. In Rabbi Zerika’s report of Rabbi Zeira’s question, only an earlier impurity belongs to the unresolved case. The appeal to the appointed time addresses later impurity. No time belongs to both strict cases. Coincidence alone falls into neither, without assigning a ruling to it. -/
namespace Talmud.ZerikaSprinklingTime
open Catalog

def words : List String := ["רִבִּי", "זְרִיקָן", "אָמַר", "רִבִּי", "זְעוּרָה", "שָׁאַל.", "פָּרִים", "הַנִּשְׂרָפִין", "וּשְׂעִירִין", "הַנִּשְׂרָפִין", "שֶׁנִּיטְמְאוּ", "מָהוּ", "שֶׁיִּשָּׂרְפוּ", "כְמִצְוָותָן.", "מַה", "צְרִיכָה", "לֵיהּ.", "בְּשֶׁנִּיטְמְאוּ", "לִפְנֵי", "זְרִיקָה.", "אֲבָל", "אִם", "נִיטְמוּ", "אָחַר", "זְרִיקָה", "קוֹרֵא", "אֲנִי", "עָלְיו", "בְּמוֹעֲדוֹ.", "אַף", "בַּשַּׁבָּת.", "בְּמוֹעֲדוֹ.", "אַף", "בְּטוּמְאָה.", "[אָמַר", "רִבִּי", "יוֹסֵי.", "וְעָדָה", "שֶׁכָּתַב", "בּוֹ", "בְמוֹעֲדוֹ", "לֵית", "שְׁמַע", "מִינָּהּ", "כְּלוּם.]", "אָמַר", "רִבִּי", "מָנָא.", "לֹא", "מִיתְמְנַע", "רִבִּי", "יוֹסֵי", "רִבִּי", "קַיֵים", "הָכָא.", "וַאֲמַר", "לֵיהּ.", "קִיֵים", "בְּפַר", "מָשִׁיחַ", "וְעֵדָה.", "וְאָמַר", "לֵיהּ."]

def unresolved (impure sprinkle : Nat) := impure < sprinkle
def appointed (impure sprinkle : Nat) := sprinkle < impure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְרִיקָן"]) else
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  false

theorem textualCase (i s : Nat) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 6 = ["רִבִּי", "זְרִיקָן", "אָמַר", "רִבִּי", "זְעוּרָה", "שָׁאַל."] ∧
     (words.drop 17).take 3 = ["בְּשֶׁנִּיטְמְאוּ", "לִפְנֵי", "זְרִיקָה."] ∧
     (words.drop 20).take 9 = ["אֲבָל", "אִם", "נִיטְמוּ", "אָחַר", "זְרִיקָה", "קוֹרֵא", "אֲנִי", "עָלְיו", "בְּמוֹעֲדוֹ."]) ∧
    (i ≠ s → (unresolved i s ↔ ¬ appointed i s)) := by
  refine ⟨by decide, ?_⟩
  unfold unresolved appointed
  omega

theorem consequence (i s : Nat) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 17).take 3 = ["בְּשֶׁנִּיטְמְאוּ", "לִפְנֵי", "זְרִיקָה."] ∧
     (words.drop 20).take 5 = ["אֲבָל", "אִם", "נִיטְמוּ", "אָחַר", "זְרִיקָה"]) ∧
    (¬ (unresolved i s ∧ appointed i s) ∧ ((¬ unresolved i s ∧ ¬ appointed i s) ↔ i = s)) := by
  refine ⟨by decide, ?_⟩
  unfold unresolved appointed
  omega

end Talmud.ZerikaSprinklingTime
