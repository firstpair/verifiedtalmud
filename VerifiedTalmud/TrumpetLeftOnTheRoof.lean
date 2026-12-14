import VerifiedTalmud.Catalog
/-! 17:1:5. The first flag records the blast, the second that the trumpet may be carried. The rule assumes it may not. The first flag marks an implement, the second a teaching from before implements were permitted to be moved. -/
namespace Talmud.TrumpetLeftOnTheRoof
open Catalog

def words : List String := ["חֲצוֹצֶרֶת.", "תּוֹקֵעַ", "הַשְּׁלִישִׁית", "בְּרֹאשׁ", "הַגַּג", "וּמַנִּיחָהּ", "בִּמְקוֹמָהּ.", "וְלֹא", "כֶלִי", "הוּא.", "אָמַר", "רִבִּי", "יוּדָן.", "קוֹדֶם", "לְהַתָּרַת", "כֵּלִים", "שָׁנוּ."]

abbrev leftInPlace (blown movable : Bool) := blown && !movable
abbrev mayMove (implement beforePermission : Bool) := implement && !beforePermission

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 10).take 3 = ["אָמַר", "רִבִּי", "יוּדָן."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 1).take 5 = ["תּוֹקֵעַ", "הַשְּׁלִישִׁית", "בְּרֹאשׁ", "הַגַּג", "וּמַנִּיחָהּ"]) ∧
    (leftInPlace true false = true ∧ leftInPlace b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 13).take 3 = ["קוֹדֶם", "לְהַתָּרַת", "כֵּלִים"]) ∧
    (mayMove true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TrumpetLeftOnTheRoof
