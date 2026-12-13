import VerifiedTalmud.Catalog
/-! 2:3:3–4. Keep compliance and honesty separate. The reported breach of trust motivates testing the inference, without assuming the wearer’s actual physical condition. The countermodel holds the bodily requirement fixed. It is a logical possibility, not a finding about the individual in the story. -/
namespace Talmud.YannaiTrustConverse
open Catalog

def paragraph3 : List String := ["אָמַר", "רִבִּי", "יַנַּאי", "תְּפִילִּין", "צְרִיכִין", "גוּף", "נָקִי."]
def paragraph4 : List String := ["מִפְּנֵי", "מַה", "לֹא", "הֶחֱזִיקוּ", "בָהֶן.", "מִפְּנֵי", "הָרַמָּאִין.", "עוּבְדָּא", "הֲוָה", "בְחַד", "בַּר", "נַשׁ", "דְּאַפְקִיד", "גַּבֵּיהּ", "חַבְרֵיהּ", "וְכָפַר", "בֵּיהּ.", "אָמַר", "לֵיהּ", "לֹא", "לָךְ", "הֵימָנִית", "אֶלָּא", "לְאִילֵּין", "דִּבְרֵישֵׁךְ", "הֵימָנִית."]

def words : List String := paragraph3 ++ paragraph4
abbrev prerequisite (wear clean : Bool) := wear = true → clean = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 1 = ["יַנַּאי"]) else
  false

theorem textualCase (honest : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 3).take 4 = ["תְּפִילִּין", "צְרִיכִין", "גוּף", "נָקִי."] ∧
     (words.drop 12).take 2 = ["מִפְּנֵי", "הָרַמָּאִין."]) ∧
    ((∃ clean : Bool, prerequisite true clean ∧ honest = false) ↔ honest = false) := by
  refine ⟨by decide, ?_⟩
  cases honest <;> decide

theorem consequence (clean honest : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 26).take 3 = ["לֹא", "לָךְ", "הֵימָנִית"] ∧
     (words.drop 29).take 4 = ["אֶלָּא", "לְאִילֵּין", "דִּבְרֵישֵׁךְ", "הֵימָנִית."]) ∧
    ((prerequisite true clean ∧ ¬ (true = true → honest = true)) ↔ clean = true ∧ honest = false) := by
  refine ⟨by decide, ?_⟩
  cases clean <;> cases honest <;> decide

end Talmud.YannaiTrustConverse
