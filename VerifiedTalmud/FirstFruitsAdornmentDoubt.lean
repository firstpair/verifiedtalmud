import VerifiedTalmud.Catalog
/-! 1:7:3. The question following the reports presents two options. Conditional on that division, an exemption would force the classification as an addition. Treating the market purchase as fixed in both proposed readings leaves both a liable and an exempt completion for demai. This does not resolve the text’s question. -/
namespace Talmud.FirstFruitsAdornmentDoubt
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "מִשּׁוּם", "יְחִידִי", "אֲנִי", "שׁוֹנֶה", "אוֹתָהּ.", "וְתַנִּי", "כֵן", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוּדָה", "אוֹמֵר", "מִשּׁוּם", "רִבִּי", "שִׁמְעוֹן.", "שְׁנִיִּם", "אֵין", "חַיָיבִין", "עֲלֵיהֶן", "חוֹמֶשׁ.", "רִבִּי", "שְׁמוּאֵל", "בֶּן", "רַב", "יִצְחָק", "בְּשֵׁם", "רַב", "הוּנָא.", "שְׁנִיִּם", "לוֹקְחִין", "אֲפִילוּ", "מִן", "הַשּׁוּק.", "מָה", "אַתְּ", "עֲבַד", "לוֹן.", "כְּתוֹסֶפֶת", "הַבִּיכּוּרִים", "אוֹ", "כְעִיטּוּר", "הַבִּיכּוּרִים.", "אִין", "תַּעַבְדִּינוֹן", "כְּתוֹסֶפֶת", "הַבִּיכּוּרִים", "פְּטוּרִין", "מִן", "הַדְּמַאי.", "אִין", "תַּעַבְדִּינוֹן", "כְּעִיטּוּר", "הַבִּיכּוּרִים", "חַיָיבִין", "בִּדְמַאי."]

inductive Role where | addition | adornment deriving DecidableEq
def liable (r : Role) := r = .adornment

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 10).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוּדָה"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 23).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בֶּן", "רַב", "יִצְחָק"]) else
  if p = «rav-huna» then decide ((words.drop 29).take 2 = ["רַב", "הוּנָא."]) else
  false

theorem textualCase (r : Role) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 36).take 9 = ["מָה", "אַתְּ", "עֲבַד", "לוֹן.", "כְּתוֹסֶפֶת", "הַבִּיכּוּרִים", "אוֹ", "כְעִיטּוּר", "הַבִּיכּוּרִים."] ∧
     (words.drop 45).take 13 = ["אִין", "תַּעַבְדִּינוֹן", "כְּתוֹסֶפֶת", "הַבִּיכּוּרִים", "פְּטוּרִין", "מִן", "הַדְּמַאי.", "אִין", "תַּעַבְדִּינוֹן", "כְּעִיטּוּר", "הַבִּיכּוּרִים", "חַיָיבִין", "בִּדְמַאי."]) ∧
    (¬ liable r ↔ r = .addition) := by
  refine ⟨by decide, ?_⟩
  cases r <;> unfold liable <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 18).take 5 = ["שְׁנִיִּם", "אֵין", "חַיָיבִין", "עֲלֵיהֶן", "חוֹמֶשׁ."] ∧
     (words.drop 31).take 5 = ["שְׁנִיִּם", "לוֹקְחִין", "אֲפִילוּ", "מִן", "הַשּׁוּק."] ∧
     (words.drop 36).take 4 = ["מָה", "אַתְּ", "עֲבַד", "לוֹן."]) ∧
    (∃ x y, x ≠ y ∧ liable x ∧ ¬ liable y) := by
  refine ⟨by decide, ?_⟩
  exact ⟨.adornment, .addition, by unfold liable; decide⟩

end Talmud.FirstFruitsAdornmentDoubt
