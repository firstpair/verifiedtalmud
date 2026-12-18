import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MournerQuorum
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 4:4:5.
MODELING: Distinguish mourners of the same death from mourners of another death following Abuna's proposed reconciliation. Keep the required quorum arbitrary. -/

def eligible (ordinary : Nat) (other : Nat) (target : Nat) := target≤ordinary+other

def allPresent (ordinary : Nat) (same : Nat) (other : Nat) (target : Nat) := target≤ordinary+other+same

def attribution5 : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "אֲבֵילִים", "עוֹלִין", "מִן", "הַמִּינְיָין.", "[וְאִית", "תַּנּוֹיֵי", "תַנֵּי.", "אֲבֵלִים", "עוֹלִים", "מִן", "הַמִּנְיָין.]", "אָמַר", "רִבִּי", "אָבוּנָה.", "מָאן", "דְּאָמַר.", "אֵין", "אֲבֵלִים", "עוֹלִין", "מִן", "הַמִּינְיָין.", "בַּאֲבֵילֵי", "אוֹתוֹ", "הַמֵּת.", "מָאן", "דְּאָמַר.", "אֲבֵילִים", "עוֹלִין", "מִן", "הַמִּינְיָין.", "בַּאֲבֵילֵי", "מֵת", "אַחֵר.", "וְהָא", "תַנֵּי.", "יוֹצֵא", "לְהִתְנַחֵם", "אֲבָל", "לֹא", "לְנַחֵם."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abuna» then decide ((attribution5.drop 16).take 2 = ["רִבִּי", "אָבוּנָה."]) else
  false

theorem apparentQuorum (ordinary : Nat) (same : Nat) (other : Nat) (target : Nat) : (participant «rebbi-abuna» = true) ∧
    (allPresent ordinary same other target ∧ ¬eligible ordinary other target ↔ ordinary+other<target ∧ target-(ordinary+other)≤same) := by
  refine ⟨by decide, ?_⟩
  unfold eligible allPresent at *
  grind

theorem reclassification (ordinary : Nat) (other : Nat) (target : Nat) : (participant «rebbi-abuna» = true) ∧
    (¬eligible ordinary other target ∧ eligible ordinary (other+1) target ↔ ordinary+other+1=target) := by
  refine ⟨by decide, ?_⟩
  unfold eligible at *
  grind

end Talmud.MournerQuorum
