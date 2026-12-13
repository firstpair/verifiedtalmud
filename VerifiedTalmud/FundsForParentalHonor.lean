import VerifiedTalmud.Catalog
/-! 1:7:5. In a model of the two proposed sources of funds, Huna bar Ḥiyya’s parental funding and the alternative are both feasible precisely up to the smaller balance. For a fixed cost of care, exactly the costs above the child’s balance and within the parent’s balance can be met on Huna bar Ḥiyya’s account alone. -/
namespace Talmud.FundsForParentalHonor
open Catalog

def words : List String := ["מִצְוֹת", "שֶׁהַבֵּן", "חַיָיב", "לַעֲשׂוֹת", "לְאָבִיו.", "אֵי", "זֶהוּ", "מוֹרָא.", "לֹא", "יוֹשֵׁב", "בִּמְקוֹמוֹ.", "וְלֹא", "מְדַבֵּר", "בִּמְקוֹמוֹ.", "וְלֹא", "סוֹתֵר", "אֶת", "דְּבָרָיו.", "אֵי", "זֶהוּ", "כִיבּוּד.", "מַאֲכִיל", "וּמַשְׁקֶה", "מַלְבִּישׁ", "וּמְכַסֶּה", "וּמַנְעִיל", "מַכְנִיס", "וּמוֹצִיא.", "מִן", "דְּמַאן.", "חוּנָה", "בַּר", "חִיָיה", "אָמַר", "מִשֶּׁלְּזָקֵן.", "וְאִית", "דְּבָעֵי", "מֵימַר.", "מִשֶּׁלּוֹ.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "חֲנִינָה.", "מְנַיִין", "אֲפִילוּ", "אָמַר", "לוֹ", "אָבִיו.", "הַשְׁלֵךְ", "אֶת", "הָאַרְנַקִי", "הָזוֹ", "לַיָּם.", "שֶׁשּׁוֹמֵעַ", "לוֹ.", "בְּהַהוּא", "דְּאִית", "לֵיהּ", "חוֹרָנִין", "וּבְעוֹשֶׂה", "הֲנָחַת", "רוּחוֹ", "שֶׁלְּאָבִיו.", "אֶחָד", "הָאִישׁ", "וְאֶחָד", "הָאִשָּׁה.", "אֶלָּא", "שֶׁהָאִישׁ", "סִפֵּיקָה", "בְיָדוֹ.", "הָאִשָּׁה", "אֵינָהּ", "סִפֵּיקָה", "בְיָדָהּ", "מִפְּנֵי", "שֶׁיֵּשׁ", "רְשׁוּת", "לָאֲחֵרִים", "עָלֶיהָ.", "נִתְאַלְמְנָה", "אוֹ", "נִתְגָּרְשָׁה", "כְּמִי", "שֶׁהִיא", "סִפֵּיקָה", "בְיָדָהּ", "לַעֲשׂוֹת."]

def sufficient (parentPays : Bool) (parent child cost : Nat) := if parentPays then cost ≤ parent else cost ≤ child

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((words.drop 30).take 3 = ["חוּנָה", "בַּר", "חִיָיה"]) else
  false

theorem textualCase (p c k : Nat) :
    (inPassage «rav-huna-b-chiya» = true ∧
     (words.drop 28).take 7 = ["מִן", "דְּמַאן.", "חוּנָה", "בַּר", "חִיָיה", "אָמַר", "מִשֶּׁלְּזָקֵן."] ∧
     (words.drop 35).take 4 = ["וְאִית", "דְּבָעֵי", "מֵימַר.", "מִשֶּׁלּוֹ."]) ∧
    (sufficient true p c k ∧ sufficient false p c k ↔ k ≤ min p c) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient, Nat.le_min]

theorem consequence (p c k : Nat) :
    (inPassage «rav-huna-b-chiya» = true ∧
     (words.drop 21).take 7 = ["מַאֲכִיל", "וּמַשְׁקֶה", "מַלְבִּישׁ", "וּמְכַסֶּה", "וּמַנְעִיל", "מַכְנִיס", "וּמוֹצִיא."] ∧
     (words.drop 28).take 2 = ["מִן", "דְּמַאן."]) ∧
    (sufficient true p c k ∧ ¬sufficient false p c k ↔ c < k ∧ k ≤ p) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient, and_comm]

end Talmud.FundsForParentalHonor
