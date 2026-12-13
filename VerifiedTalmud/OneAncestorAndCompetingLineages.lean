import VerifiedTalmud.Catalog
/-! 4:9:3. If every family traces its origin to the same ancestor Adam, no two can ground a claim of distinct origins on the identity of that ancestor. The argument acknowledges contention even within a common line. Two distinct families can have the same ancestor, so distinct family identities alone do not prove distinct origins. -/
namespace Talmud.OneAncestorAndCompetingLineages
open Catalog

def words : List String := ["לְפִיכָךְ", "נִבְרָא", "אָדָם", "כול׳.", "אָדָם", "נִבְרָא", "יְחִידִי", "בָעוֹלָם", "מִפְּנֵי", "הַמִּשְׁפָּחוֹת", "שֶׁלֹּא", "יְהוּ", "מִתְגָּרוֹת", "זוֹ", "בְזוֹ.", "וַהֲלֹא", "דְבָרִים", "קַל", "וָחוֹמֶר.", "וּמָה", "אִם", "בִּזְמַן", "שֶׁהֵן", "בְּנֵי", "אַב", "אֶחָד", "מִתְגָּרוֹת", "זוֹ", "בְזוֹ.", "אִילּוּ", "הָיוּ", "בְנֵי", "שְׁנַיִם", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה.", "דָּבָר", "אַחֵר.", "שֶׁלֹּא", "יְהוּ", "הַצַּדִּיקִים", "אוֹמְרִים.", "אָנוּ", "בְנֵי", "צַדִּיק", "וְאַתֶּם", "בְּנֵי", "רְשָׁעִים."]

def ancestryClaim (a b : Person) := a ≠ b

def inPassage (p : Person) : Bool :=
  if p = «adam» then decide ((words.drop 2).take 1 = ["אָדָם"]) else
  false

theorem textualCase (origin : Nat → Person) :
    (inPassage «adam» = true ∧
     (words.drop 4).take 11 = ["אָדָם", "נִבְרָא", "יְחִידִי", "בָעוֹלָם", "מִפְּנֵי", "הַמִּשְׁפָּחוֹת", "שֶׁלֹּא", "יְהוּ", "מִתְגָּרוֹת", "זוֹ", "בְזוֹ."] ∧
     (words.drop 23).take 6 = ["בְּנֵי", "אַב", "אֶחָד", "מִתְגָּרוֹת", "זוֹ", "בְזוֹ."]) ∧
    ((∀ f, origin f = «adam») → ∀ a b, ¬ ancestryClaim (origin a) (origin b)) := by
  refine ⟨by decide, ?_⟩
  intro h a b
  unfold ancestryClaim
  rw [h a,h b]
  exact fun h => h rfl

theorem consequence (a : Person) :
    (inPassage «adam» = true ∧
     (words.drop 19).take 10 = ["וּמָה", "אִם", "בִּזְמַן", "שֶׁהֵן", "בְּנֵי", "אַב", "אֶחָד", "מִתְגָּרוֹת", "זוֹ", "בְזוֹ."] ∧
     (words.drop 29).take 8 = ["אִילּוּ", "הָיוּ", "בְנֵי", "שְׁנַיִם", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה."]) ∧
    (∃ f g : Nat, f ≠ g ∧ ¬ ancestryClaim ((fun _ : Nat => a) f) ((fun _ : Nat => a) g)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨0,1,by decide,fun h => h rfl⟩

end Talmud.OneAncestorAndCompetingLineages
