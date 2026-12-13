import VerifiedTalmud.Catalog
/-! 4:4:9. Rabbi Yose’s initial point imposes the fine while Rabbi Yona’s final point does not yet do so exactly in the half-open interval between them. A time exists with the fine due under the early view alone precisely if the final stage is strictly later. -/
namespace Talmud.YonaAndTheTimeOfTheFine
open Catalog

def words : List String := ["לְעוֹלָם", "אֵין", "הַבַּעַל", "לוֹקֶה", "וְלֹא", "נוֹתֵן", "מֵאָה", "סֶלַע", "עַד", "שֶׁיִּסָּקֵלוּ", "הָעֵדִים.", "קְנָס", "אֵימָתַי", "הוּא", "מִתְחַיֵיב.", "רִבִּי", "יוֹנָה", "אָמַר.", "בְּסוֹף.", "רִבִּי", "יוֹסֵה", "אוֹמֵר.", "מִשָּׁעָה", "רִאשׁוֹנָה.", "מְתִיב", "רִבִּי", "יוֹסֵי", "לְרִבִּי", "יוֹנָה.", "עַל", "דַּעְתָּךְ", "דְּתֵימַר.", "בְּסוֹף.", "לוֹקֶה", "וְנוֹתֵן", "מֵאָה", "סֶלַע", "בִּשְׁלֹשָׁה", "וְהָעֵדִים", "נִסְקָלִין", "בִּשְׁלֹשָׁה", "וְעֶשְׂרִים.", "אָמַר", "רִבִּי", "מָנָא.", "אֲפִילוּ", "עַל", "רִבִּי", "יוֹסֵי", "דְכִי", "אַתְיָיא", "מַקְשֵׁייהּ", "כְּמָאן", "דָּמַר.", "עֵדִים", "זוֹמְמִין", "צְרִיכִין", "הַתְרָיָיה.", "וְלֹא", "הִתְרָה", "בָהֶן", "לוֹקֶה", "וְנוֹתֵן", "מֵאָה", "סֶלַע", "בִּשְׁלֹשָׁה", "וְהָעֵדִים", "נִסְקָלִין", "בִּשְׁלֹשָׁה", "וְעֶשְׂרִים.", "אָמַר", "רִבִּי", "אַבָּמָרִי.", "מָאן", "דָּמַר", "דּוּ", "כֵן."]

def accrued (event now : Nat) := event ≤ now

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 15).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 19).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  false

theorem textualCase (first last t : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 11).take 4 = ["קְנָס", "אֵימָתַי", "הוּא", "מִתְחַיֵיב."] ∧
     (words.drop 18).take 1 = ["בְּסוֹף."] ∧
     (words.drop 22).take 2 = ["מִשָּׁעָה", "רִאשׁוֹנָה."]) ∧
    ((accrued first t ∧ ¬ accrued last t) ↔ first ≤ t ∧ t < last) := by
  refine ⟨by decide, ?_⟩
  unfold accrued
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 22).take 2 = ["מִשָּׁעָה", "רִאשׁוֹנָה."] ∧
     (words.drop 18).take 1 = ["בְּסוֹף."]) ∧
    ((∃ t, accrued a t ∧ ¬ accrued b t) ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  unfold accrued
  constructor
  · rintro ⟨t,h,k⟩
    omega
  · intro h
    exact ⟨a,by omega,by omega⟩

end Talmud.YonaAndTheTimeOfTheFine
